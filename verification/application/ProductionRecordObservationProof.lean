import ProductionPrimaryFieldProof
import RecordRelabelProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor raw_primary primary_size primary_returns)

namespace ProductionBcdRecord

def fieldAgreement (used : Usize) (reading : core.result.Result Float DataRecordError)
    (field : core.result.Result Data DataRecordError) : Prop :=
  match reading, field with
  | .Err error, .Err actual => actual = error
  | .Ok value, .Ok datum => datum.value = some (DataType.Number value) ∧ datum.size = used
  | _, _ => False

def numericObservation (input : Slice U8) (total : Usize)
    (reading : core.result.Result Float DataRecordError) (item : Item) (count : Usize) : Prop :=
  count.val = min total.val input.val.length ∧
  match reading, item with
  | .Err error, .Err actual => actual = error
  | .Ok reading, .Ok record =>
    record.data.value = some (.Number reading) ∧
    record.raw_bytes.val = input.val.take total.val
  | _, _ => False

private theorem total_add (used total : Usize) (sized : total.val = 2 + used.val) :
    2#usize + used = ok total := by
  have fits : (2#usize : Usize).val + used.val ≤ Usize.max := by
    change 2 + used.val ≤ _
    rw [← sized]
    scalar_tac
  have added := Usize.add_spec (x := 2#usize) (y := used) fits
  cases returned : 2#usize + used with
  | div => simp [returned] at added
  | vis _ _ => simp [returned] at added
  | ret count =>
    rw [returned, spec_ok] at added
    have same : count = total := UScalar.eq_of_val_eq (added.trans sized.symm)
    simp [same]

private theorem error_count (input : Slice U8) (used total : Usize)
    (sized : total.val = 2 + used.val) :
    ((Usize.checked_add used 2#usize).filter
      (fun total => total != 0#usize && decide (total.val ≤ input.val.length))).getD input.len =
        (if total.val ≤ input.val.length then total else input.len) := by
  have two : (2#usize).val = 2 := rfl
  have cap : total.val ≤ Usize.max := by scalar_tac
  have range : used.val + (2#usize).val ≤ Usize.max := by omega
  have check := Usize.checked_add_bv_spec used 2#usize
  have addition : Usize.checked_add used 2#usize = some total := by
    cases ran : Usize.checked_add used 2#usize with
    | none =>
      rw [ran] at check
      omega
    | some sum =>
      rw [ran] at check
      have same : sum = total := UScalar.eq_of_val_eq (by rw [sized, check.2.1, two]; omega)
      simp [same]
  have nz : total ≠ 0#usize := by
    intro same
    have values := congrArg UScalar.val same
    change total.val = 0 at values
    omega
  by_cases fits : total.val ≤ input.val.length <;> simp [addition, fits, nz, Option.filter]

def valueObservation (input : Slice U8) (total : Usize)
    (reading : core.result.Result DataType DataRecordError) (item : Item) (count : Usize) : Prop :=
  count.val = min total.val input.val.length ∧
  match reading, item with
  | .Err error, .Err actual => actual = error
  | .Ok reading, .Ok record =>
    record.data.value = some reading ∧
    record.raw_bytes.val = input.val.take total.val
  | _, _ => False

def valueAgreement (used : Usize) (reading : core.result.Result DataType DataRecordError)
    (field : core.result.Result Data DataRecordError) : Prop :=
  match reading, field with
  | .Err error, .Err actual => actual = error
  | .Ok value, .Ok datum => datum.value = some value ∧ datum.size = used
  | _, _ => False

theorem preserving_field_result (input : Slice U8) (order : Bool)
    (raw : RawDataRecordHeader) (metadata : ProcessedDataRecordHeader) (coding : DataFieldCoding)
    (used total : Usize) (sized : total.val = 2 + used.val)
    (field : core.result.Result Data DataRecordError) (reading : core.result.Result DataType DataRecordError)
    (knownWidth : coding.data_size (input.drop 2#usize) = ok (some used))
    (successFits : ∀ value, reading = .Ok value → total.val ≤ input.val.length)
    (preserves : ∀ datum, field = .Ok datum → DataRecord.proof_relabel_data datum metadata order = ok datum)
    (agree : valueAgreement used reading field) :
    ∃ item count, ProductionWholeFieldRecord.fieldResult input order raw metadata coding
      2#usize field = ok (item, count) ∧ valueObservation input total reading item count := by
  cases reading with
  | Err error =>
    cases field with
    | Ok datum => exact False.elim agree
    | Err actual =>
      subst actual
      let count := if total.val ≤ input.val.length then total else input.len
      refine ⟨.Err error, count, ?_, ?_⟩
      · simp [ProductionWholeFieldRecord.fieldResult, knownWidth, count]
        exact error_count input used total sized
      · by_cases fits : total.val ≤ input.val.length
        · simp [valueObservation, count, fits]
        · simp [valueObservation, count, fits, Nat.le_of_not_ge fits]
  | Ok value =>
    cases field with
    | Err error => exact False.elim agree
    | Ok datum =>
      obtain ⟨readingExact, size⟩ := agree
      have relabelled := preserves datum rfl
      have fits := successFits value rfl
      let recordBytes : Slice U8 := Slice.from (input.val.take total.val) (by scalar_tac)
      let record : DataRecord := ⟨⟨raw, metadata⟩, datum, recordBytes⟩
      refine ⟨.Ok record, recordBytes.len, ?_, ?_⟩
      · simp [ProductionWholeFieldRecord.fieldResult, relabelled, Data.get_size, size, total_add used total sized,
          core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, fits,
          record, recordBytes, List.slice]
      · simp [valueObservation, record, recordBytes, Nat.min_eq_left fits, readingExact]

theorem value_field_result (input : Slice U8) (order : Bool)
    (raw : RawDataRecordHeader) (metadata : ProcessedDataRecordHeader) (coding : DataFieldCoding)
    (used total : Usize) (sized : total.val = 2 + used.val)
    (field : core.result.Result Data DataRecordError) (reading : core.result.Result DataType DataRecordError)
    (knownWidth : coding.data_size (input.drop 2#usize) = ok (some used))
    (successFits : ∀ value, reading = .Ok value → total.val ≤ input.val.length)
    (noText : ∀ value, reading = .Ok value → ∀ text, value ≠ .Text text)
    (agree : valueAgreement used reading field) :
    ∃ item count, ProductionWholeFieldRecord.fieldResult input order raw metadata coding
      2#usize field = ok (item, count) ∧ valueObservation input total reading item count :=
  preserving_field_result input order raw metadata coding used total sized field reading knownWidth successFits
    (by
      intro datum exactDatum
      subst field
      cases reading with
      | Err error => exact False.elim agree
      | Ok value =>
        exact ProductionRecordRelabel.nontext datum metadata order (by
          intro text same
          exact noText value rfl text (Option.some.inj (agree.1.symm.trans same)))) agree

theorem numeric_field_result (input : Slice U8) (order : Bool)
    (raw : RawDataRecordHeader) (metadata : ProcessedDataRecordHeader) (coding : DataFieldCoding)
    (used total : Usize) (sized : total.val = 2 + used.val)
    (field : core.result.Result Data DataRecordError) (reading : core.result.Result Float DataRecordError)
    (knownWidth : coding.data_size (input.drop 2#usize) = ok (some used))
    (successFits : ∀ value, reading = .Ok value → total.val ≤ input.val.length)
    (agree : fieldAgreement used reading field) :
    ∃ item count, ProductionWholeFieldRecord.fieldResult input order raw metadata coding
      2#usize field = ok (item, count) ∧ numericObservation input total reading item count := by
  let value : core.result.Result DataType DataRecordError :=
    match reading with
    | .Ok number => .Ok (.Number number)
    | .Err error => .Err error
  have success : ∀ v, value = .Ok v → total.val ≤ input.val.length := by
    cases reading with
    | Ok number => exact fun _ _ => successFits number rfl
    | Err error => simp [value]
  have noText : ∀ v, value = .Ok v → ∀ text, v ≠ .Text text := by
    cases reading with
    | Ok number =>
      intro v exactValue text
      change core.result.Result.Ok (.Number number) = .Ok v at exactValue
      cases exactValue
      simp
    | Err error => simp [value]
  have shared : valueAgreement used value field := by cases reading <;> cases field <;> exact agree
  obtain ⟨item, count, returned, observed⟩ :=
    value_field_result input order raw metadata coding used total sized field value knownWidth success noText shared
  exact ⟨item, count, returned, by cases reading <;> cases item <;> exact observed⟩

end ProductionBcdRecord
