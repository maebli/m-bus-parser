import PublicRecordHeaderProof
import RecordIntegerFieldProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace PublicIntegerRecord

def signedInteger (wire : List U8) (headerLength : Nat) (width : Usize) : I64 :=
  ⟨BitVec.ofInt 64 (BinaryField.mathematicalValue ((wire.drop headerLength).take width.val))⟩

def outcome (wire : List U8) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (width : Usize) (number : F64) (result : core.result.Result DataRecord DataRecordError) : Prop :=
  let headerLength := RecordHeaderSize.rawSize raw
  if wire.length < headerLength + width.val then
    result = .Err .InsufficientData
  else
    let field : Data := ⟨some (.Number number), width⟩
    decodedRecord raw processed field (wire.take (headerLength + width.val)) result

private theorem width_bound (coding : DataFieldCoding) (width : Usize)
    (fixed : FieldDecode.fixedBinaryWidth coding = some width) : width.val ≤ 8 := by
  cases coding <;> simp [FieldDecode.fixedBinaryWidth] at fixed
  all_goals subst width
  all_goals decide

theorem parse (data : Slice U8) (header : Option LongTplHeader)
    (raw : RawDataRecordHeader) (vib : value_information.ValueInformationBlock)
    (dif : DataInformation) (vif : value_information.ValueInformation) (width : Usize)
    (readRaw : rawHeader data = ok (.Ok raw)) (present : raw.value_information_block = some vib)
    (readDif : DateTimeCodingProof.decodeDif raw.data_information_block = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif vib = ok (.Ok vif))
    (nonDate : vib.value_information.data.val % 128 ≠ 0x6C)
    (nonDateTime : vib.value_information.data.val % 128 ≠ 0x6D)
    (fixed : FieldDecode.fixedBinaryWidth dif.data_field_coding = some width)
    (number : F64)
    (convert : RecordHeaderSize.rawSize raw + width.val ≤ data.val.length →
      integer_as_float (signedInteger data.val (RecordHeaderSize.rawSize raw) width) = ok number) :
    publicRecord data header ⦃ outcome data.val raw ⟨some dif, some vif⟩ width number ⦄ := by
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
  have widthBound := width_bound dif.data_field_coding width fixed
  have parsedField : (recordCoding processed).parse remaining header =
      FieldDecode.expectedInteger remaining.val width :=
    FieldDecode.fixedBinaryValue _ _ _ _ fixed
  by_cases truncated : data.val.length < RecordHeaderSize.rawSize raw + width.val
  · have shortPayload : remaining.val.length < width.val := by omega
    have rejected : (recordCoding processed).parse remaining header = ok (.Err .InsufficientData) := by
      simpa [FieldDecode.expectedInteger, shortPayload] using parsedField
    apply spec_mono (RecordParseConsumption.field_error data header 0#usize raw processed size
      .InsufficientData readRaw readProcessed sizeValue rejected)
    rintro ⟨result, _⟩ ⟨agreed, _⟩
    simpa [outcome, truncated] using agreed
  · have enough : ¬data.val.length - RecordHeaderSize.rawSize raw < width.val := by omega
    have rounded : integer_as_float
        ⟨BitVec.ofInt 64 (BinaryField.mathematicalValue
          ((data.val.drop (RecordHeaderSize.rawSize raw)).take width.val))⟩ = ok number :=
      convert (Nat.le_of_not_gt truncated)
    let field : Data := ⟨some (.Number number), width⟩
    have accepted : (recordCoding processed).parse remaining header = ok (.Ok field) := by
      rw [parsedField, FieldDecode.expectedInteger, payloadBytes, List.length_drop, ite_eq_right enough]
      simp [Nat.min_eq_left widthBound, Nat.not_lt_of_ge widthBound, rounded, field]
    have additionFits : size.val + field.size.val ≤ Usize.max := by
      have inputBound : data.val.length ≤ Usize.max := by scalar_tac
      have fieldSize : field.size.val = width.val := rfl
      omega
    apply spec_mono (RecordParseConsumption.successful_consumption data header 0#usize raw processed
      size field readRaw readProcessed sizeValue accepted additionFits)
    rintro ⟨result, _⟩ ⟨agreed, _⟩
    simpa [outcome, truncated, sizeValue, field] using agreed

theorem simple_record (data : Slice U8) (header : Option LongTplHeader)
    (difByte vifByte : U8) (payload : List U8) (dif : DataInformation)
    (vif : value_information.ValueInformation) (width : Usize)
    (wire : data.val = difByte :: vifByte :: payload) (short : difByte.val < 128)
    (ordinary : difByte.val % 16 ≠ 15) (shortVif : vifByte.val < 128) (binary : vifByte ≠ 0x7C#u8)
    (readDif : DateTimeCodingProof.decodeDif ⟨⟨difByte⟩, none⟩ = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif ⟨⟨vifByte⟩, none, none⟩ = ok (.Ok vif))
    (nonDate : vifByte.val % 128 ≠ 0x6C) (nonDateTime : vifByte.val % 128 ≠ 0x6D)
    (fixed : FieldDecode.fixedBinaryWidth dif.data_field_coding = some width)
    (number : F64)
    (convert : 2 + width.val ≤ data.val.length →
      integer_as_float (signedInteger data.val 2 width) = ok number) :
    publicRecord data header
      ⦃ outcome data.val (simpleHeader difByte vifByte) ⟨some dif, some vif⟩ width number ⦄ := by
  exact parse data header (simpleHeader difByte vifByte) _ dif vif width
    (simple_header_reads data difByte vifByte payload wire short ordinary shortVif binary)
    rfl readDif readVif nonDate nonDateTime fixed number convert

#print axioms parse
#print axioms simple_record

end PublicIntegerRecord
