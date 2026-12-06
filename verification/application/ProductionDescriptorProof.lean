import ProductionDescriptorReadProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record m_bus_application_layer.variable_user_data

namespace ProductionDescriptors

noncomputable abbrev next := FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next
noncomputable abbrev decode := compact.IteratorFormatRecordsResultFormatRecordDataRecordError.next.closure.Insts.CoreOpsFunctionFnMutTupleResultFormatRecordDataRecordError.call_mut
theorem initial (frame : FormatFrame) : frame.records = ok ⟨frame.descriptors⟩ := rfl

theorem exhausted (cursor : FormatRecords) (empty : cursor.remaining.val = []) :
    next cursor = ok (none, cursor) := by
  simp [next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next, core.slice.Slice.is_empty, empty, Slice.length]

theorem error_exhausts (cursor rest : FormatRecords) (error : DataRecordError)
    (returned : next cursor = ok (some (.Err error), rest)) :
    rest.remaining.val = [] ∧ next rest = ok (none, rest) := by
  unfold next FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next at returned
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq] at returned
  split at returned
  · simp at returned
  · obtain ⟨⟨decoded, nextState, back⟩, _, evaluated⟩ := bind_returned returned
    cases decoded with
    | Ok rec => simp [m_bus_application_layer.core.result.Result.is_err, read_discriminant, lift] at evaluated
    | Err e =>
      simp [m_bus_application_layer.core.result.Result.is_err, read_discriminant, lift] at evaluated
      rw [← evaluated.2]
      exact ⟨rfl, exhausted _ rfl⟩

def closureAgrees (input : Slice U8) : Prop := ∀ outcome,
  read_descriptor input = ok outcome →
    ∃ item state back, decode input () = ok (item, state, back) ∧
      match outcome with
      | .Ok (record, rest) => item = .Ok record ∧ back state = rest
      | .Err error => item = .Err error

theorem next_from_projection (input : Slice U8) (outcome : core.result.Result (FormatRecord × Slice U8) DataRecordError)
    (present : input.val ≠ []) (relation : closureAgrees input) (evaluated : read_descriptor input = ok outcome) :
    next ⟨input⟩ = ok (afterStep outcome) := by
  obtain ⟨item, state, back, ran, agrees⟩ := relation outcome evaluated
  have nonzero : input.length ≠ 0 := by simpa [Slice.length] using present
  unfold decode at ran
  cases outcome with
  | Ok pair =>
    obtain ⟨record, rest⟩ := pair
    obtain ⟨rfl, sameRest⟩ := agrees
    simp [next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
      core.slice.Slice.is_empty, nonzero, ran, afterStep, m_bus_application_layer.core.result.Result.is_err,
      read_discriminant, sameRest]
  | Err error =>
    subst item
    simp [next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
      core.slice.Slice.is_empty, nonzero, ran, afterStep, m_bus_application_layer.core.result.Result.is_err,
      read_discriminant, lift]

theorem next_progress (cursor remaining : FormatRecords) (record : FormatRecord)
    (relation : closureAgrees cursor.remaining) (complete : ∃ result, read_descriptor cursor.remaining = ok result)
    (returned : next cursor = ok (some (.Ok record), remaining)) :
    0 < record.raw_bytes.val.length ∧ record.raw_bytes.val ++ remaining.remaining.val = cursor.remaining.val ∧
      remaining.remaining.val.length < cursor.remaining.val.length := by
  by_cases empty : cursor.remaining.val = []
  · rw [exhausted cursor empty] at returned
    simp at returned
  · obtain ⟨result, run⟩ := complete
    have projected := next_from_projection cursor.remaining result empty relation run
    rw [returned] at projected
    cases result with
    | Err err => simp [afterStep] at projected
    | Ok pair =>
      obtain ⟨decoded, rest⟩ := pair
      simp [afterStep] at projected
      obtain ⟨rfl, rfl⟩ := projected
      exact successful_read _ _ _ run

#print axioms next_progress

#print axioms exhausted
#print axioms error_exhausts
#print axioms next_from_projection

end ProductionDescriptors
