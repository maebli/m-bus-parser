import PublicRecordHeaderProof
import RecordTextFieldProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace PublicTextRecord

def outcome (wire : List U8) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) :
    core.result.Result DataRecord DataRecordError → Prop
  | .Err error => FieldDecode.variableTextOutcome (wire.drop (RecordHeaderSize.rawSize raw)) (.Err error)
  | .Ok record => record.data_record_header = ⟨raw, processed⟩ ∧
    record.raw_bytes.val = wire.take (RecordHeaderSize.rawSize raw + record.data.size.val) ∧
    FieldDecode.variableTextOutcome (wire.drop (RecordHeaderSize.rawSize raw)) (.Ok record.data)

private theorem text_size_bounded (wire : List U8) (field : Data)
    (agrees : FieldDecode.variableTextOutcome wire (.Ok field)) : field.size.val ≤ wire.length := by
  cases wire with
  | nil => cases agrees
  | cons length payload =>
    simp only [FieldDecode.variableTextOutcome] at agrees
    split at agrees
    · cases agrees
    · obtain ⟨_, _, _, same, _, size⟩ := agrees
      cases same
      simp only [List.length_cons]
      omega

theorem parse (data : Slice U8) (header : Option LongTplHeader)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (readRaw : rawHeader data = ok (.Ok raw)) (readProcessed : processedHeader raw = ok (.Ok processed))
    (fieldCoding : recordCoding processed = .VariableLength)
    (text : ∀ marker, (data.val.drop (RecordHeaderSize.rawSize raw)).head? = some marker → marker.val ≤ 191) :
    publicRecord data header ⦃ outcome data.val raw processed ⦄ := by
  apply public_spec
  have headerFits := (accepted_header_bounds data raw readRaw).2
  let size := Usize.ofNatCore (RecordHeaderSize.rawSize raw) (by scalar_tac)
  have sizeValue : size.val = RecordHeaderSize.rawSize raw := by simp [size]
  let remaining := data.drop size
  have bytes : remaining.val = data.val.drop (RecordHeaderSize.rawSize raw) := by simp [remaining, sizeValue]
  have checked := FieldDecode.variable_length_text remaining header (by simpa only [bytes] using text)
  rw [← fieldCoding] at checked
  cases parsed : (recordCoding processed).parse remaining header with
  | vis effect continuation => simp [parsed] at checked
  | div => simp [parsed] at checked
  | ret fieldResult =>
    rw [parsed, spec_ok] at checked
    cases fieldResult with
    | Err error =>
      apply spec_mono (RecordParseConsumption.field_error data header 0#usize raw processed size error
        readRaw readProcessed sizeValue parsed)
      rintro ⟨_, _⟩ ⟨rfl, _⟩
      simpa only [outcome, bytes] using checked
    | Ok field =>
      have fieldBound := text_size_bounded remaining.val field checked
      rw [bytes, List.length_drop] at fieldBound
      have fits : size.val + field.size.val ≤ Usize.max := by
        have inputBound := data.property
        omega
      apply spec_mono (successful_consumption data header 0#usize raw processed size field
        readRaw readProcessed sizeValue parsed fits)
      rintro ⟨result, _⟩ ⟨agreed, _⟩
      cases result with
      | Err error => cases agreed
      | Ok record =>
        obtain ⟨exactHeader, exactField, exactBytes⟩ := agreed
        exact ⟨exactHeader, by simpa only [exactField, sizeValue] using exactBytes,
          by simpa only [exactField, bytes] using checked⟩

theorem simple_record (data : Slice U8) (header : Option LongTplHeader)
    (difByte vifByte : U8) (payload : List U8) (dif : DataInformation) (vif : value_information.ValueInformation)
    (wire : data.val = difByte :: vifByte :: payload) (short : difByte.val < 128)
    (ordinary : difByte.val % 16 ≠ 15) (shortVif : vifByte.val < 128) (binary : vifByte ≠ 0x7C#u8)
    (readDif : DateTimeCodingProof.decodeDif ⟨⟨difByte⟩, none⟩ = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif ⟨⟨vifByte⟩, none, none⟩ = ok (.Ok vif))
    (nonDate : vifByte.val % 128 ≠ 0x6C) (nonDateTime : vifByte.val % 128 ≠ 0x6D)
    (coding : dif.data_field_coding = .VariableLength)
    (text : ∀ marker, payload.head? = some marker → marker.val ≤ 191) :
    publicRecord data header ⦃ outcome data.val (simpleHeader difByte vifByte) ⟨some dif, some vif⟩ ⦄ := by
  let raw := simpleHeader difByte vifByte
  apply parse data header raw ⟨some dif, some vif⟩
    (simple_header_reads data difByte vifByte payload wire short ordinary shortVif binary)
    (ordinary_processed_header raw _ dif vif rfl readDif readVif nonDate nonDateTime) coding
  have two : RecordHeaderSize.rawSize raw = 2 := rfl
  simpa only [two, wire, List.drop_succ_cons, List.drop_zero] using text

#print axioms simple_record

end PublicTextRecord
