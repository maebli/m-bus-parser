import DataFieldProof
import RecordParseConsumptionProof
import RecordHeaderSizeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

noncomputable section
namespace RecordIterator

abbrev RecordResult := core.result.Result DataRecord DataRecordError

def selected (data : Slice U8) (cursor start : Usize) (special : Option SpecialFunctions) : Prop :=
  DataField.firstRecord cursor.val (data.val.drop cursor.val) = (start.val, special)

def advances (data : Slice U8) (cursor : Usize) (P : RecordResult → Prop) :
    Option RecordResult × Usize → Prop
  | (some record, next) => P record ∧ cursor.val < next.val ∧ next.val ≤ data.val.length
  | (none, _) => False

private theorem selection (data : Slice U8) (cursor start : Usize) (special : Option SpecialFunctions)
    (found : selected data cursor start special) :
    next_record_start data cursor ⦃ result => result = (start, special) ∧ cursor.val ≤ start.val ⦄ := by
  apply spec_mono (spec_and (DataField.start_correct data cursor) (DataField.start_bounds data cursor))
  rintro ⟨actual, kind⟩ ⟨agreement, lower, _⟩
  rw [selected] at found
  rw [found] at agreement
  have same := Prod.mk.inj agreement
  have sameOffset : actual = start := UScalar.eq_of_val_eq same.1
  exact ⟨Prod.ext sameOffset same.2, sameOffset ▸ lower⟩

private theorem selected_progress (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (special : Option SpecialFunctions) (P : RecordResult → Prop)
    (found : selected data cursor start special) (beforeEnd : start.val < data.val.length)
    (decoded : DataRecord.parse (data.drop start) header 0#usize ⦃ fun (result, used) =>
      P result ∧ 0 < used.val ∧ used.val ≤ (data.drop start).val.length ⦄) :
    next_record data header cursor ⦃ advances data cursor P ⦄ := by
  unfold next_record
  apply spec_bind (selection data cursor start special found)
  rintro _ ⟨rfl, lower⟩
  have within : start.val ≤ data.val.length := Nat.le_of_lt beforeEnd
  have suffixLength : (data.drop start).val.length = data.val.length - start.val := by simp
  simp [Slice.len, Nat.not_le_of_gt beforeEnd, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
  rcases special with _ | (special | special | special | special | special)
  case some.GlobalReadoutRequest =>
    step
    apply spec_bind decoded
    rintro ⟨record, used⟩ ⟨agreed, _, _⟩
    simp [spec_ok, advances]
    exact ⟨agreed, by omega, by omega⟩
  all_goals
    apply spec_bind decoded
    rintro ⟨record, used⟩ ⟨agreed, positive, fits⟩
  case some.ManufacturerSpecific | some.MoreRecordsFollow =>
    simp [spec_ok, advances]
    exact ⟨agreed, by omega⟩
  all_goals
    step
    simp only [advances]
    exact ⟨agreed, by omega, by omega⟩

theorem raw_header_error (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (error : DataRecordError) (special : Option SpecialFunctions) (found : selected data cursor start special)
    (beforeEnd : start.val < data.val.length) (rejected : rawHeader (data.drop start) = ok (.Err error)) :
    next_record data header cursor ⦃ advances data cursor (· = .Err error) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  rw [RecordParseConsumption.raw_header_error _ _ _ error rejected]
  simp [Slice.len, beforeEnd, spec_ok]

theorem dife_error (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (first : U8) (tail : List U8) (error : DataInformationError)
    (wire : (data.drop cursor).val = first :: tail) (ordinary : first.val % 16 ≠ 15)
    (extension : 128 ≤ first.val) (malformed : DataField.extensionLength 0 tail = .error error) :
    next_record data header cursor ⦃ result =>
      result = (some (.Err (.DataInformationError error)), Slice.len data) ⦄ := by
  have suffix : data.val.drop cursor.val = first :: tail := by simpa using wire
  have found : selected data cursor cursor none := by
    simp [selected, suffix, DataField.firstRecord, ordinary]
  have beforeEnd : cursor.val < data.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have parsed := RecordParseConsumption.parse_dife_error (data.drop cursor) header 0#usize
    first tail error wire extension malformed
  have within : cursor.val ≤ data.val.length := Nat.le_of_lt beforeEnd
  have suffixLength : (data.drop cursor).val.length = data.val.length - cursor.val := by simp
  unfold next_record
  apply spec_bind (selection data cursor cursor none found)
  rintro _ ⟨rfl, _⟩
  simp [Slice.len, Nat.not_le_of_gt beforeEnd, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    within, parsed]
  step
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem processed_header_error (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (raw : RawDataRecordHeader) (error : DataRecordError) (special : Option SpecialFunctions) (found : selected data cursor start special)
    (beforeEnd : start.val < data.val.length)
    (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (rejected : processedHeader raw = ok (.Err error)) :
    next_record data header cursor ⦃ advances data cursor (· = .Err error) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  rw [RecordParseConsumption.processed_header_error _ _ _ raw error rawDecoded rejected]
  simp [Slice.len, beforeEnd, spec_ok]

theorem header_beyond_data (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (special : Option SpecialFunctions) (found : selected data cursor start special) (beforeEnd : start.val < data.val.length)
    (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw) (oversized : (data.drop start).val.length < size.val) :
    next_record data header cursor ⦃ advances data cursor (· = .Err .InsufficientData) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  rw [RecordParseConsumption.header_beyond_data _ _ _ raw processed size rawDecoded
    processedDecoded headerSize oversized]
  simp [Slice.len, beforeEnd, spec_ok]

theorem field_error (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (size : Usize) (error : DataRecordError)
    (special : Option SpecialFunctions) (found : selected data cursor start special) (beforeEnd : start.val < data.val.length)
    (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (fieldRejected : (recordCoding processed).parse ((data.drop start).drop size) header = ok (.Err error)) :
    next_record data header cursor ⦃ advances data cursor (· = .Err error) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  apply spec_mono (RecordParseConsumption.field_error _ _ _ _ _ _ _
    rawDecoded processedDecoded headerSize fieldRejected)
  rintro ⟨result, used⟩ ⟨agreed, exactSize⟩
  have nonempty : 0 < (data.drop start).val.length := by
    simp
    omega
  have bounds := RecordRecovery.expected_bounds
    (RecordSize.declaredSize (recordCoding processed) ((data.drop start).val.drop size.val))
    size.val (data.drop start).val.length
  exact ⟨agreed, exactSize ▸ bounds.2 nonempty, exactSize ▸ bounds.1⟩

theorem successful_record (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (size : Usize) (field : Data)
    (special : Option SpecialFunctions) (found : selected data cursor start special) (beforeEnd : start.val < data.val.length)
    (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (fieldDecoded : (recordCoding processed).parse ((data.drop start).drop size) header = ok (.Ok field))
    (addFits : size.val + field.size.val ≤ Usize.max) :
    next_record data header cursor ⦃ advances data cursor
      (decodedRecord raw processed field ((data.val.drop start.val).take (size.val + field.size.val))) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  apply spec_mono (RecordParseConsumption.successful_consumption _ _ _ _ _ _ _
    rawDecoded processedDecoded headerSize fieldDecoded addFits)
  rintro ⟨result, used⟩ ⟨agreed, exactSize⟩
  obtain ⟨positiveHeader, headerFits⟩ := accepted_header_bounds (data.drop start) raw rawDecoded
  exact ⟨by simpa using agreed, by omega, by omega⟩

theorem reserved_field_error (data : Slice U8) (header : Option LongTplHeader) (cursor start : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (size : Usize) (error : DataRecordError)
    (special : Option SpecialFunctions) (found : selected data cursor start special)
    (beforeEnd : start.val < data.val.length) (rawDecoded : rawHeader (data.drop start) = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (reserved : recordCoding processed = .SpecialFunctions .Reserved)
    (fieldRejected : (DataFieldCoding.SpecialFunctions .Reserved).parse ((data.drop start).drop size) header =
      ok (.Err error)) :
    next_record data header cursor ⦃ advances data cursor (· = .Err error) ⦄ := by
  apply selected_progress data header cursor start special _ found beforeEnd
  apply spec_mono (RecordParseConsumption.reserved_field_error _ _ _ _ _ _ _
    rawDecoded processedDecoded headerSize reserved fieldRejected)
  rintro ⟨result, used⟩ ⟨agreed, exactSize⟩
  have nonempty : 0 < (data.drop start).val.length := by
    simp
    omega
  exact ⟨agreed, by omega, by omega⟩

#print axioms raw_header_error
#print axioms dife_error
#print axioms processed_header_error
#print axioms header_beyond_data
#print axioms field_error
#print axioms successful_record
#print axioms reserved_field_error

theorem progress_of_termination (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (within : cursor.val ≤ data.val.length)
    (terminates : ∀ start : Usize, cursor.val ≤ start.val → ∀ inside : start.val < data.val.length,
      ¬DataField.skippedDif data.val[start.val] → DataRecord.parse (data.drop start) header 0#usize ⦃ _ => True ⦄) :
    next_record data header cursor ⦃ fun (record, next) =>
      match record with
      | none => next.val = data.val.length
      | some _ => cursor.val < next.val ∧ next.val ≤ data.val.length ⦄ := by
  apply DataField.next_progress data header cursor within
  intro start lower beforeEnd candidate
  let remaining := data.drop start
  have nonempty : 0 < remaining.val.length := by simpa [remaining] using beforeEnd
  have checked := terminates start lower beforeEnd candidate
  change DataRecord.parse remaining header 0#usize ⦃ _ ⦄ at checked ⊢
  cases returned : DataRecord.parse remaining header 0#usize with
  | ret value =>
    obtain ⟨result, used⟩ := value
    obtain ⟨fits, positive⟩ := returned_consumption remaining header 0#usize used result returned
    exact (spec_ok _).2 ⟨positive nonempty, fits⟩
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

#print axioms progress_of_termination

set_option maxHeartbeats 1500000 in
theorem returned_progress (data : Slice U8) (header : Option LongTplHeader) (cursor next : Usize)
    (result : RecordResult) (returned : next_record data header cursor = ok (some result, next)) :
    cursor.val < next.val ∧ next.val ≤ data.val.length := by
  unfold next_record at returned
  obtain ⟨⟨offset, special⟩, scanned, atOffset⟩ := DataField.bind_returns returned
  have scanBounds := DataField.start_bounds data cursor
  rw [scanned] at scanBounds
  have lower := ((spec_ok _).mp scanBounds).1
  by_cases past : data.val.length ≤ offset.val
  · simp [Slice.len, past] at atOffset
  have beforeEnd : offset.val < data.val.length := Nat.lt_of_not_ge past
  have within : offset.val ≤ data.val.length := Nat.le_of_lt beforeEnd
  have suffixLength : (data.drop offset).val.length = data.val.length - offset.val := by simp
  have nonempty : 0 < (data.drop offset).val.length := by omega
  have checkedAdd (amount actual : Usize)
      (fits : offset.val + amount.val ≤ data.val.length) (added : offset + amount = ok actual) :
      actual.val = offset.val + amount.val := by
    have lengthBound : data.val.length ≤ Usize.max := by scalar_tac
    have checked := Usize.add_spec (x := offset) (y := amount) (Nat.le_trans fits lengthBound)
    rw [added] at checked
    simpa only [spec_ok] using checked
  simp [Slice.len, past, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within] at atOffset
  rcases special with _ | (special | special | special | special | special)
  case some.GlobalReadoutRequest =>
    obtain ⟨actual, added, parsed⟩ := DataField.bind_returns atOffset
    obtain ⟨⟨_, _⟩, _, finished⟩ := DataField.bind_returns parsed
    have same : actual = next := (Prod.mk.inj (Result.ok_injective finished)).2
    have one : (1#usize).val = 1 := rfl
    have exact := checkedAdd 1#usize actual (by omega) added
    rw [← same]
    omega
  all_goals
    obtain ⟨⟨record, consumed⟩, parsed, afterParse⟩ := DataField.bind_returns atOffset
  case some.ManufacturerSpecific | some.MoreRecordsFollow =>
    have same := (Prod.mk.inj (Result.ok_injective afterParse)).2
    rw [← same]
    simp
    omega
  all_goals
    obtain ⟨actual, added, finished⟩ := DataField.bind_returns afterParse
    have same : actual = next := (Prod.mk.inj (Result.ok_injective finished)).2
    obtain ⟨fits, positive⟩ := returned_consumption (data.drop offset) header 0#usize consumed record parsed
    have exact := checkedAdd consumed actual (by omega) added
    have positiveSize := positive nonempty
    rw [← same]
    omega

#print axioms returned_progress

theorem remaining_decreases (data : Slice U8) (header : Option LongTplHeader)
    (cursor next : Usize) (record : RecordResult)
    (returned : next_record data header cursor = ok (some record, next)) :
    data.val.length - next.val < data.val.length - cursor.val := by
  have ⟨advances, within⟩ := returned_progress data header cursor next record returned
  omega

theorem new_correct (data : Slice U8) (header : Option LongTplHeader) :
    DataRecords.new data header = ok ⟨0#usize, data, header⟩ := rfl

theorem parse_data_records_correct (data : Slice U8) :
    parse_data_records data = ok ⟨0#usize, data, none⟩ := rfl

theorem parse_data_records_with_header_correct (data : Slice U8) (header : LongTplHeader) :
    parse_data_records_with_header data header = ok ⟨0#usize, data, some header⟩ := rfl

theorem from_slice_correct (data : Slice U8) :
    DataRecords.Insts.CoreConvertFromSharedASliceU8.from data = ok ⟨0#usize, data, none⟩ := rfl

theorem from_slice_with_header_correct (data : Slice U8) (header : LongTplHeader) :
    DataRecords.Insts.CoreConvertFromPairSharedASliceU8SharedALongTplHeader.from (data, header) =
      ok ⟨0#usize, data, some header⟩ := rfl

#print axioms new_correct
#print axioms parse_data_records_correct
#print axioms parse_data_records_with_header_correct
#print axioms from_slice_correct
#print axioms from_slice_with_header_correct

inductive SomeSteps (data : Slice U8) (header : Option LongTplHeader) : Usize → Nat → Prop
  | zero (cursor : Usize) : SomeSteps data header cursor 0
  | step {cursor next : Usize} {record : RecordResult} {count : Nat}
      (returned : next_record data header cursor = ok (some record, next))
      (rest : SomeSteps data header next count) : SomeSteps data header cursor (count + 1)

theorem some_steps_le_remaining {data : Slice U8} {header : Option LongTplHeader}
    {cursor : Usize} {count : Nat} (steps : SomeSteps data header cursor count) :
    count ≤ data.val.length - cursor.val := by
  induction steps with
  | zero => omega
  | step returned _ ih =>
    have decrease := remaining_decreases _ _ _ _ _ returned
    omega

#print axioms some_steps_le_remaining

theorem initialized_steps_le_input (state : DataRecords) (data : Slice U8)
    (header : Option LongTplHeader) (count : Nat)
    (initialized : DataRecords.new data header = ok state)
    (steps : SomeSteps state.data state.long_tpl_header state.offset count) :
    count ≤ data.val.length := by
  rw [new_correct] at initialized
  have same := Result.ok_injective initialized
  subst state
  simpa using some_steps_le_remaining steps

#print axioms initialized_steps_le_input

inductive CompleteRun (data : Slice U8) (header : Option LongTplHeader) :
    Usize → List RecordResult → Usize → Prop
  | stop {cursor final : Usize} (finished : next_record data header cursor = ok (none, final)) :
      CompleteRun data header cursor [] final
  | yieldRecord {cursor next final : Usize} {record : RecordResult} {rest : List RecordResult}
      (returned : next_record data header cursor = ok (some record, next))
      (tail : CompleteRun data header next rest final) :
      CompleteRun data header cursor (record :: rest) final

theorem complete_run_unique {data : Slice U8} {header : Option LongTplHeader}
    {cursor firstEnd secondEnd : Usize} {first second : List RecordResult}
    (one : CompleteRun data header cursor first firstEnd)
    (two : CompleteRun data header cursor second secondEnd) : first = second ∧ firstEnd = secondEnd := by
  induction one generalizing second secondEnd with
  | stop finished =>
    cases two with
    | stop other =>
      rw [finished] at other
      exact ⟨rfl, (Prod.mk.inj (Result.ok_injective other)).2⟩
    | yieldRecord returned _ => simp [finished] at returned
  | yieldRecord returned _ ih =>
    cases two with
    | stop finished => simp [returned] at finished
    | yieldRecord other rest =>
      rw [returned] at other
      obtain ⟨records, cursor⟩ := Prod.mk.inj (Result.ok_injective other)
      cases cursor
      cases Option.some.inj records
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

theorem complete_run_bounds {data : Slice U8} {header : Option LongTplHeader}
    {cursor final : Usize} {records : List RecordResult}
    (run : CompleteRun data header cursor records final) :
    records.length ≤ data.val.length - cursor.val ∧ final.val = max cursor.val data.val.length := by
  induction run with
  | stop finished => exact ⟨Nat.zero_le _, DataField.terminal_cursor _ _ _ _ finished⟩
  | yieldRecord returned _ ih =>
    have ⟨advanced, fits⟩ := returned_progress _ _ _ _ _ returned
    simp only [List.length_cons]
    constructor <;> omega

theorem complete_run_skipped_prefix (data : Slice U8) (header : Option LongTplHeader)
    (cursor start final : Usize) (padding rest : List U8) (records : List RecordResult)
    (wire : data.val.drop cursor.val = padding ++ rest)
    (atStart : start.val = cursor.val + padding.length)
    (skipped : ∀ byte ∈ padding, DataField.skippedDif byte) :
    CompleteRun data header cursor records final ↔ CompleteRun data header start records final := by
  have same := DataField.next_after_skipped_prefix data header cursor start padding rest wire atStart skipped
  constructor
  · intro run
    cases run with
    | stop finished => exact .stop (same.symm.trans finished)
    | yieldRecord returned tail => exact .yieldRecord (same.symm.trans returned) tail
  · intro run
    cases run with
    | stop finished => exact .stop (same.trans finished)
    | yieldRecord returned tail => exact .yieldRecord (same.trans returned) tail

theorem record_start_count_decreases (data : Slice U8) (header : Option LongTplHeader)
    (cursor next : Usize) (record : RecordResult)
    (returned : next_record data header cursor = ok (some record, next)) :
    DataField.recordStartCount (data.val.drop next.val) < DataField.recordStartCount (data.val.drop cursor.val) := by
  have ⟨advanced, fits⟩ := returned_progress data header cursor next record returned
  let width := next.val - cursor.val
  let span := (data.val.drop cursor.val).take width
  have spanLength : span.length = width := by simp [span, width]; omega
  have atNext : next.val = cursor.val + span.length := by rw [spanLength]; dsimp [width]; omega
  have splitWire : data.val.drop cursor.val = span ++ data.val.drop next.val := by
    calc
      _ = span ++ (data.val.drop cursor.val).drop width := (List.take_append_drop ..).symm
      _ = _ := by rw [List.drop_drop]; congr 2; dsimp [width]; omega
  have actual : ¬ ∀ byte ∈ span, DataField.skippedDif byte := by
    intro skipped
    have same := DataField.next_after_skipped_prefix data header cursor next span _ splitWire atNext skipped
    have impossible := (returned_progress data header next next record (same.symm.trans returned)).1
    exact (Nat.lt_irrefl _) impossible
  have positive : 0 < DataField.recordStartCount span := by
    unfold DataField.recordStartCount
    by_contra! zero
    apply actual
    have none := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
    simpa using none
  rw [splitWire]
  simpa [DataField.recordStartCount] using Nat.lt_add_of_pos_left (n := DataField.recordStartCount (data.val.drop next.val)) positive

theorem complete_run_start_bound {data : Slice U8} {header : Option LongTplHeader}
    {cursor final : Usize} {records : List RecordResult}
    (run : CompleteRun data header cursor records final) :
    records.length ≤ DataField.recordStartCount (data.val.drop cursor.val) := by
  induction run with
  | stop _ => exact Nat.zero_le _
  | yieldRecord returned _ ih =>
    have decrease := record_start_count_decreases _ _ _ _ _ returned
    simp only [List.length_cons]
    omega

#print axioms complete_run_skipped_prefix
#print axioms complete_run_start_bound

theorem complete_run_exists (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (decode : ∀ start : Usize, cursor.val ≤ start.val → ∀ inside : start.val < data.val.length,
      ¬DataField.skippedDif data.val[start.val] → StagesReturn (data.drop start) header) :
    ∃ records final, CompleteRun data header cursor records final := by
  by_cases past : data.val.length ≤ cursor.val
  · have stopped := DataField.next_terminal data header cursor past
    cases returned : next_record data header cursor with
    | ret value =>
      rw [returned, spec_ok] at stopped
      exact ⟨[], cursor, .stop (by rw [returned, stopped])⟩
    | vis effect continuation => simp [returned] at stopped
    | div => simp [returned] at stopped
  · have canStep := progress_of_termination data header cursor (by omega)
      (fun start lower inside candidate =>
        terminates_of_stages _ _ _ (decode start lower inside candidate))
    cases returned : next_record data header cursor with
    | ret value =>
      obtain ⟨item, next⟩ := value
      cases item with
      | none => exact ⟨[], next, .stop returned⟩
      | some record =>
        have advanced := (returned_progress data header cursor next record returned).1
        obtain ⟨records, final, tail⟩ := complete_run_exists data header next
          (fun start lower fits => decode start (by omega) fits)
        exact ⟨record :: records, final, .yieldRecord returned tail⟩
    | vis effect continuation => simp [returned] at canStep
    | div => simp [returned] at canStep
termination_by data.val.length - cursor.val
decreasing_by exact remaining_decreases _ _ _ _ _ returned

#print axioms complete_run_unique
#print axioms complete_run_bounds
#print axioms complete_run_exists

end RecordIterator
