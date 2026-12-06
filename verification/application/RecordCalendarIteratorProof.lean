import RecordIteratorProof
import RecordCalendarProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

namespace RecordCalendarIterator

def outcome (layout : RecordCalendar.Layout) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (bytes : List U8) (start : Nat) : Option RecordIterator.RecordResult × Usize → Prop :=
  let headerSize := RecordHeaderSize.rawSize raw
  let recordBytes := bytes.drop start
  fun (record, next) =>
    match record with
    | none => False
    | some result =>
      match layout.fieldOutcome (recordBytes.drop headerSize) with
      | .Ok field =>
        decodedRecord raw processed field (recordBytes.take (headerSize + layout.width.val)) result ∧
          next.val = start + (headerSize + layout.width.val)
      | .Err _ => result = .Err .InsufficientData ∧ next.val = bytes.length

private theorem selected_ordinary (data : Slice U8) (cursor start : Usize)
    (found : RecordIterator.selected data cursor start none) :
    next_record_start data cursor ⦃ result => result = (start, none) ⦄ := by
  apply spec_mono (DataField.start_correct data cursor)
  rintro ⟨offset, special⟩ exactSelection
  rw [RecordIterator.selected] at found
  rw [found] at exactSelection
  have exactPair := Prod.mk.inj exactSelection
  exact Prod.ext (UScalar.eq_of_val_eq exactPair.1) exactPair.2

private theorem parse_bounded (layout : RecordCalendar.Layout) (data : Slice U8)
    (header : Option LongTplHeader) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (coding : recordCoding processed = layout.coding) :
    DataRecord.parse data header 0#usize ⦃ result =>
      RecordCalendar.outcome layout raw processed data.val (RecordHeaderSize.rawSize raw) result ∧
        result.2.val ≤ data.val.length ⦄ := by
  have checked := RecordCalendar.parse layout data header 0#usize raw processed rawDecoded processedDecoded coding
  cases returned : DataRecord.parse data header 0#usize with
  | ret pair =>
    obtain ⟨record, used⟩ := pair
    rw [returned, spec_ok] at checked
    exact (spec_ok _).2 ⟨checked, (returned_consumption data header 0#usize used record returned).1⟩
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

theorem next (layout : RecordCalendar.Layout) (data : Slice U8) (header : Option LongTplHeader)
    (cursor start : Usize) (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (found : RecordIterator.selected data cursor start none) (beforeEnd : start.val < data.val.length)
    (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (coding : recordCoding processed = layout.coding) :
    next_record data header cursor ⦃ outcome layout raw processed data.val start.val ⦄ := by
  unfold next_record
  apply spec_bind (selected_ordinary data cursor start found)
  rintro _ rfl
  have within : start.val ≤ data.val.length := Nat.le_of_lt beforeEnd
  have suffixLength : (data.drop start).val.length = data.val.length - start.val := by simp
  simp [Slice.len, Nat.not_le_of_gt beforeEnd, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
  apply spec_bind (parse_bounded layout (data.drop start) header raw processed rawDecoded processedDecoded coding)
  rintro ⟨result, used⟩ ⟨parsed, fits⟩
  have sumFits : start.val + used.val ≤ Usize.max := by scalar_tac
  apply spec_bind (Usize.add_spec (x := start) (y := used) sumFits)
  intro next nextValue
  apply (spec_ok _).2
  cases field : layout.fieldOutcome ((data.val.drop start.val).drop (RecordHeaderSize.rawSize raw)) with
  | Ok decoded =>
    simp only [RecordCalendar.outcome, Slice.getElem!_val_drop, field] at parsed
    simp only [outcome, field]
    exact ⟨parsed.1, nextValue.trans (congrArg (start.val + ·) parsed.2)⟩
  | Err error =>
    simp only [RecordCalendar.outcome, Slice.getElem!_val_drop, field] at parsed
    simp only [outcome, field]
    have consumed : used.val = data.val.length - start.val := by simpa only [List.length_drop] using parsed.2
    exact ⟨parsed.1, by omega⟩

#print axioms next

end RecordCalendarIterator
