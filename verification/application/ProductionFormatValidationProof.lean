import ProductionFormatRawTotalProof

open Aeneas Aeneas.Std Result m_bus_application_layer compact m_bus_core

namespace ProductionFormatValidation

noncomputable abbrev next := FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next

inductive Run : FormatRecords → Bool → Prop
  | exhausted {cursor rest} (step : next cursor = ok (none, rest)) : Run cursor true
  | rejected {cursor rest error} (step : next cursor = ok (some (.Err error), rest)) : Run cursor false
  | descriptor {cursor rest record valid}
      (step : next cursor = ok (some (.Ok record), rest)) (tail : Run rest valid) : Run cursor valid

private def outcome (valid : Bool) : core.result.Result Unit ApplicationLayerError :=
  if valid then .Ok () else .Err (.InvalidPayload (toStr "format descriptor"))

theorem run_exact {cursor : FormatRecords} {valid : Bool} (run : Run cursor valid) :
    check_remaining_descriptors cursor = ok (outcome valid) := by
  induction run with
  | exhausted step =>
    unfold next at step
    rw [check_remaining_descriptors, step, bind_ok]
    rfl
  | rejected step =>
    unfold next at step
    rw [check_remaining_descriptors, step, bind_ok]
    rfl
  | descriptor step _ tail =>
    unfold next at step
    rw [check_remaining_descriptors, step, bind_ok]
    exact tail

theorem run_unique {cursor : FormatRecords} {first second : Bool}
    (a : Run cursor first) (b : Run cursor second) : first = second := by
  have eq := (run_exact a).symm.trans (run_exact b)
  cases first <;> cases second <;> simp_all [outcome]

abbrev MetadataReturns := ∀ bytes : Slice U8, bytes.val ≠ [] → ProductionDescriptors.MetadataReturns bytes

theorem run_exists (ascii : ProductionVifWire.AsciiLaw) (returns : MetadataReturns) (cursor : FormatRecords) : ∃ valid, Run cursor valid := by
  obtain ⟨⟨item, rest⟩, step⟩ := ProductionDescriptors.projected_returns_of_metadata ascii cursor (returns cursor.remaining)
  cases item with
  | none => exact ⟨true, .exhausted step⟩
  | some entry =>
    cases entry with
    | Err _ => exact ⟨false, .rejected step⟩
    | Ok record =>
      have smaller := (ProductionDescriptors.projected_progress cursor rest record step).2.2
      obtain ⟨valid, tail⟩ := run_exists ascii returns rest
      exact ⟨valid, .descriptor step tail⟩
termination_by cursor.remaining.val.length

noncomputable def validDescriptors (wire : List U8) : Bool := by
  classical
  exact decide (∃ slice : Slice U8, slice.val = wire ∧ Run ⟨slice⟩ true)

theorem wire_agreement {bytes : Slice U8} {valid : Bool} (run : Run ⟨bytes⟩ valid) :
    validDescriptors bytes.val = valid := by
  classical
  unfold validDescriptors
  cases valid with
  | true => exact decide_eq_true ⟨bytes, rfl, run⟩
  | false =>
    apply decide_eq_false
    rintro ⟨other, eq, accept⟩
    have same : other = bytes := Slice.ext _ _ eq
    subst other
    exact Bool.noConfusion (run_unique run accept)

theorem validation_exact (ascii : ProductionVifWire.AsciiLaw) (returns : MetadataReturns) (frame : FormatFrame) :
    check_descriptors frame = ok (if validDescriptors frame.descriptors.val then .Ok () else
      .Err (.InvalidPayload (toStr "format descriptor"))) := by
  obtain ⟨valid, run⟩ := run_exists ascii returns ⟨frame.descriptors⟩
  simp [check_descriptors, FormatFrame.records, run_exact run, wire_agreement run, outcome]

inductive Prefix : FormatRecords → List FormatRecord → FormatRecords → Prop
  | empty (cursor) : Prefix cursor [] cursor
  | record {cursor rest record tail last}
      (step : next cursor = ok (some (.Ok record), rest)) (remainder : Prefix rest tail last) :
      Prefix cursor (record :: tail) last

theorem prefix_bytes {first last : FormatRecords} {records : List FormatRecord}
    (trace : Prefix first records last) :
    records.flatMap (fun record => record.raw_bytes.val) ++ last.remaining.val = first.remaining.val ∧
    records.length + last.remaining.val.length ≤ first.remaining.val.length := by
  induction trace with
  | empty => simp
  | record step _ tail =>
    obtain ⟨positive, bytes, shorter⟩ := ProductionDescriptors.projected_progress _ _ _ step
    refine ⟨?_, ?_⟩
    · simpa [List.append_assoc, tail.1] using bytes
    · simp only [List.length_cons]
      omega

private theorem exhausted_empty (cursor rest : FormatRecords) (step : next cursor = ok (none, rest)) :
    cursor.remaining.val = [] := by
  by_contra present
  have nonzero : cursor.remaining.length ≠ 0 := by simpa [Slice.length] using present
  unfold next FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next at step
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq, nonzero, ↓reduceIte] at step
  obtain ⟨out, _, finished⟩ := ProductionDescriptors.bind_returned step
  cases out with
  | Ok pair =>
    obtain ⟨record, suffix⟩ := pair
    simp at finished
  | Err error => simp [lift] at finished

theorem run_partition {cursor : FormatRecords} {valid : Bool} (run : Run cursor valid) :
    ∃ records last, Prefix cursor records last ∧
      (if valid then last.remaining.val = [] else
        ∃ error rest, next last = ok (some (.Err error), rest)) := by
  induction run with
  | exhausted step =>
    exact ⟨[], _, .empty _, exhausted_empty _ _ step⟩
  | rejected step =>
    exact ⟨[], _, .empty _, _, _, step⟩
  | descriptor step _ tail =>
    obtain ⟨records, last, trace, finish⟩ := tail
    exact ⟨_ :: records, last, .record step trace, finish⟩

theorem accepted_partition {bytes : Slice U8} (run : Run ⟨bytes⟩ true) :
    ∃ records last, Prefix ⟨bytes⟩ records last ∧ last.remaining.val = [] ∧
      records.flatMap (fun record => record.raw_bytes.val) = bytes.val ∧
      records.length ≤ bytes.val.length := by
  obtain ⟨records, last, trace, empty⟩ := run_partition run
  have cleared : last.remaining.val = [] := empty
  obtain ⟨split, count⟩ := prefix_bytes trace
  exact ⟨records, last, trace, cleared, by simpa [cleared] using split, by simpa [cleared] using count⟩

#print axioms accepted_partition
#print axioms run_partition

#print axioms run_exact
#print axioms run_exists
#print axioms validation_exact

end ProductionFormatValidation
