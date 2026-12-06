import RecordParseConsumptionProof
import RecordCalendarFieldProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

namespace RecordCalendar

inductive Layout where
  | typeG
  | typeF
  | typeJ
  | typeI

def Layout.coding : Layout → DataFieldCoding
  | .typeG => .DateTypeG
  | .typeF => .DateTimeTypeF
  | .typeJ => .DateTimeTypeJ
  | .typeI => .DateTimeTypeI

def Layout.width : Layout → Usize
  | .typeG => 2#usize
  | .typeF => 4#usize
  | .typeJ => 3#usize
  | .typeI => 6#usize

def Layout.fieldOutcome : Layout → List U8 → core.result.Result Data DataRecordError
  | .typeG => FieldDecode.typeGOutcome
  | .typeF => FieldDecode.typeFOutcome
  | .typeJ => FieldDecode.typeJOutcome
  | .typeI => FieldDecode.typeIOutcome

def outcome (layout : Layout) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (bytes : List U8) (headerSize : Nat) (result : core.result.Result DataRecord DataRecordError × Usize) : Prop :=
  match layout.fieldOutcome (bytes.drop headerSize) with
  | .Ok field =>
    decodedRecord raw processed field (bytes.take (headerSize + layout.width.val)) result.1 ∧
      result.2.val = headerSize + layout.width.val
  | .Err _ => result.1 = .Err .InsufficientData ∧ result.2.val = bytes.length

private theorem field_shape (layout : Layout) (payload : List U8) :
    match layout.fieldOutcome payload with
    | .Ok field => field.size = layout.width ∧ layout.width.val ≤ payload.length
    | .Err error => error = .InsufficientData ∧ payload.length < layout.width.val := by
  cases layout
  · rcases payload with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [Layout.fieldOutcome, Layout.width, FieldDecode.typeGOutcome]
  · rcases payload with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp [Layout.fieldOutcome, Layout.width, FieldDecode.typeFOutcome]
  · rcases payload with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      simp [Layout.fieldOutcome, Layout.width, FieldDecode.typeJOutcome]
  · rcases payload with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp [Layout.fieldOutcome, Layout.width, FieldDecode.typeIOutcome]

private theorem field_result (layout : Layout) (payload : Slice U8) (header : Option LongTplHeader) :
    layout.coding.parse payload header = ok (layout.fieldOutcome payload.val) := by
  have checked : layout.coding.parse payload header ⦃ result => result = layout.fieldOutcome payload.val ⦄ := by
    cases layout
    · exact FieldDecode.date_type_g payload header
    · exact FieldDecode.date_time_type_f payload header
    · exact FieldDecode.time_value payload header
    · exact FieldDecode.date_time_type_i payload header
  cases returned : layout.coding.parse payload header with
  | ret result => simp [returned, spec_ok] at checked; rw [checked]
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

theorem accepted (layout : Layout) (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (coding : recordCoding processed = layout.coding) :
    DataRecord.parse data header prior ⦃ outcome layout raw processed data.val size.val ⦄ := by
  have fieldDecoded := field_result layout (data.drop size) header
  rw [← coding] at fieldDecoded
  have shape := field_shape layout ((data.drop size).val)
  have headerFits : size.val ≤ data.val.length := headerSize ▸ (accepted_header_bounds data raw rawDecoded).2
  cases selected : layout.fieldOutcome (data.drop size).val with
  | Err error =>
    rw [selected] at shape fieldDecoded
    obtain ⟨errorKind, short⟩ := shape
    subst error
    have insufficient : ¬ size.val + layout.width.val ≤ data.val.length := by
      simp only [Slice.getElem!_val_drop, List.length_drop] at short
      omega
    apply spec_mono (field_error data header prior raw processed size .InsufficientData
      rawDecoded processedDecoded headerSize fieldDecoded)
    rintro ⟨result, used⟩ ⟨rejected, consumed⟩
    have declared : RecordSize.declaredSize (recordCoding processed) (data.val.drop size.val) =
        some layout.width.val := by
      rw [coding]
      cases layout <;> rfl
    rw [declared] at consumed
    have selectedBytes : layout.fieldOutcome (data.val.drop size.val) = .Err .InsufficientData := by simpa using selected
    simpa [outcome, selectedBytes, RecordRecovery.expected, insufficient] using And.intro rejected consumed
  | Ok field =>
    rw [selected] at shape fieldDecoded
    obtain ⟨width, enough⟩ := shape
    have totalFits : size.val + field.size.val ≤ data.val.length := by
      simp only [Slice.getElem!_val_drop, List.length_drop] at enough
      rw [width]
      omega
    have addFits : size.val + field.size.val ≤ Usize.max := by scalar_tac
    apply spec_mono (successful_consumption data header prior raw processed size field
      rawDecoded processedDecoded headerSize fieldDecoded addFits)
    rintro ⟨result, used⟩ ⟨record, consumed⟩
    rw [Nat.min_eq_left totalFits, width] at consumed
    rw [width] at record
    have selectedBytes : layout.fieldOutcome (data.val.drop size.val) = .Ok field := by simpa using selected
    simpa [outcome, selectedBytes] using And.intro record consumed

theorem parse (layout : Layout) (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (coding : recordCoding processed = layout.coding) :
    DataRecord.parse data header prior ⦃ outcome layout raw processed data.val (RecordHeaderSize.rawSize raw) ⦄ := by
  have headerFits := (accepted_header_bounds data raw rawDecoded).2
  have fits : RecordHeaderSize.rawSize raw ≤ Usize.max := by scalar_tac
  have sized := RecordHeaderSize.raw_size_exact raw fits
  cases returned : raw.get_size with
  | ret size =>
    rw [returned, spec_ok] at sized
    simpa [sized] using accepted layout data header prior raw processed size rawDecoded processedDecoded sized coding
  | vis effect continuation => simp [returned] at sized
  | div => simp [returned] at sized

#print axioms parse

end RecordCalendar
