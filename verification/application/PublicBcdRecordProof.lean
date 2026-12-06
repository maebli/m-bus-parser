import PublicRecordHeaderProof
import RecordBcdFieldProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace PublicBcdRecord

def outcome (wire : List U8) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (lsbOrder : Bool) (digits : Usize) (number : U64 → I32 → F64)
    (result : core.result.Result DataRecord DataRecordError) : Prop :=
  let headerLength := RecordHeaderSize.rawSize raw
  let byteCount := digits.val / 2
  let fieldAgrees := BcdMagnitude.fastAgrees (wire.drop headerLength) lsbOrder byteCount 1 number
  match result with
  | .Err error => fieldAgrees (.Err error)
  | .Ok record =>
    record.data_record_header = ⟨raw, processed⟩ ∧
      record.raw_bytes.val = wire.take (headerLength + byteCount) ∧
      fieldAgrees (.Ok record.data)

theorem parse (data : Slice U8) (header : Option LongTplHeader)
    (raw : RawDataRecordHeader) (vib : value_information.ValueInformationBlock)
    (dif : DataInformation) (vif : value_information.ValueInformation) (digits : Usize)
    (readRaw : rawHeader data = ok (.Ok raw)) (present : raw.value_information_block = some vib)
    (readDif : DateTimeCodingProof.decodeDif raw.data_information_block = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif vib = ok (.Ok vif))
    (nonDate : vib.value_information.data.val % 128 ≠ 0x6C)
    (nonDateTime : vib.value_information.data.val % 128 ≠ 0x6D)
    (fixed : FieldDecode.fixedBcdDigits dif.data_field_coding = some digits)
    (number : U64 → I32 → F64)
    (convert : RecordHeaderSize.rawSize raw + digits.val / 2 ≤ data.val.length →
      ∀ value sign, bcd_number_to_float value sign = ok (number value sign)) :
    publicRecord data header
      ⦃ outcome data.val raw ⟨some dif, some vif⟩ (FieldDecode.bcdLsbOrder header) digits number ⦄ := by
  let processed : ProcessedDataRecordHeader := ⟨some dif, some vif⟩
  have readProcessed : processedHeader raw = ok (.Ok processed) :=
    ordinary_processed_header raw vib dif vif present readDif readVif nonDate nonDateTime
  apply public_spec
  have headerFits := (accepted_header_bounds data raw readRaw).2
  let size := Usize.ofNatCore (RecordHeaderSize.rawSize raw) (by scalar_tac)
  have sizeValue : size.val = RecordHeaderSize.rawSize raw := by simp [size]
  let remaining := data.drop size
  have payloadBytes : remaining.val = data.val.drop (RecordHeaderSize.rawSize raw) := by
    simp [remaining, sizeValue]
  have payloadLength : remaining.val.length = data.val.length - RecordHeaderSize.rawSize raw := by
    rw [payloadBytes, List.length_drop]
  have fieldChecked : (recordCoding processed).parse remaining header
      ⦃ BcdMagnitude.fastAgrees remaining.val (FieldDecode.bcdLsbOrder header) (digits.val / 2) 1 number ⦄ := by
    by_cases truncated : data.val.length < RecordHeaderSize.rawSize raw + digits.val / 2
    · have shortPayload : remaining.val.length < digits.val / 2 := by omega
      apply spec_mono (FieldDecode.fixedBcdTruncated _ remaining header digits fixed shortPayload)
      rintro result rfl
      simp [BcdMagnitude.fastAgrees, Nat.not_le_of_gt shortPayload]
    · exact FieldDecode.fixedBcdValue _ remaining header digits fixed number (convert (Nat.le_of_not_gt truncated))
  cases parsed : (recordCoding processed).parse remaining header with
  | vis effect continuation => simp [parsed] at fieldChecked
  | div => simp [parsed] at fieldChecked
  | ret fieldResult =>
    rw [parsed, spec_ok] at fieldChecked
    cases fieldResult with
    | Err error =>
      apply spec_mono (RecordParseConsumption.field_error data header 0#usize raw processed size error
        readRaw readProcessed sizeValue parsed)
      rintro ⟨result, _⟩ ⟨rfl, _⟩
      simpa [outcome, payloadBytes] using fieldChecked
    | Ok field =>
      have fits : digits.val / 2 ≤ remaining.val.length := by
        by_contra! short
        simp [BcdMagnitude.fastAgrees, Nat.not_le_of_gt short] at fieldChecked
      have fieldSize : field.size.val = digits.val / 2 := by
        have accepted := fieldChecked
        rw [BcdMagnitude.fastAgrees, ite_eq_left fits] at accepted
        obtain ⟨_, _, _, _, _, size, _⟩ := accepted
        exact size
      have additionFits : size.val + field.size.val ≤ Usize.max := by
        have inputBound : data.val.length ≤ Usize.max := by scalar_tac
        omega
      apply spec_mono (RecordParseConsumption.successful_consumption data header 0#usize raw processed
        size field readRaw readProcessed sizeValue parsed additionFits)
      rintro ⟨result, _⟩ ⟨agreed, _⟩
      cases result with
      | Err error => simp [decodedRecord] at agreed
      | Ok record =>
        obtain ⟨exactHeader, exactField, exactBytes⟩ := agreed
        exact ⟨exactHeader, by simpa [sizeValue, fieldSize] using exactBytes,
          by simpa [exactField, payloadBytes] using fieldChecked⟩

theorem simple_record (data : Slice U8) (header : Option LongTplHeader)
    (difByte vifByte : U8) (payload : List U8) (dif : DataInformation)
    (vif : value_information.ValueInformation) (digits : Usize)
    (wire : data.val = difByte :: vifByte :: payload) (short : difByte.val < 128)
    (ordinary : difByte.val % 16 ≠ 15) (shortVif : vifByte.val < 128) (binary : vifByte ≠ 0x7C#u8)
    (readDif : DateTimeCodingProof.decodeDif ⟨⟨difByte⟩, none⟩ = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif ⟨⟨vifByte⟩, none, none⟩ = ok (.Ok vif))
    (nonDate : vifByte.val % 128 ≠ 0x6C) (nonDateTime : vifByte.val % 128 ≠ 0x6D)
    (fixed : FieldDecode.fixedBcdDigits dif.data_field_coding = some digits)
    (number : U64 → I32 → F64)
    (convert : 2 + digits.val / 2 ≤ data.val.length →
      ∀ value sign, bcd_number_to_float value sign = ok (number value sign)) :
    publicRecord data header
      ⦃ outcome data.val (simpleHeader difByte vifByte) ⟨some dif, some vif⟩
        (FieldDecode.bcdLsbOrder header) digits number ⦄ := by
  exact parse data header (simpleHeader difByte vifByte) _ dif vif digits
    (simple_header_reads data difByte vifByte payload wire short ordinary shortVif binary)
    rfl readDif readVif nonDate nonDateTime fixed number convert

#print axioms parse
#print axioms simple_record

end PublicBcdRecord
