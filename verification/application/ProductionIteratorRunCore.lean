import IteratorOnMetadata

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open ProductionRecordIterator

namespace ProductionIteratorRun

inductive Run : DataRecords → List Item → DataRecords → Prop
  | stop (returned : next state = ok (none, final)) : Run state [] final
  | yield (returned : next state = ok (some item, after)) (rest : Run after items final) :
      Run state (item :: items) final

theorem run_unique (left : Run start items final) (right : Run start other endState) :
    items = other ∧ final = endState := by
  induction left generalizing other endState with
  | stop returned =>
    cases right with
    | stop rightRun => exact ⟨rfl, congrArg Prod.snd (Result.ok_injective (returned.symm.trans rightRun))⟩
    | yield rightRun _ =>
      have impossible := congrArg Prod.fst (Result.ok_injective (returned.symm.trans rightRun))
      contradiction
  | yield returned _ ih =>
    cases right with
    | stop rightRun =>
      have impossible := congrArg Prod.fst (Result.ok_injective (returned.symm.trans rightRun))
      contradiction
    | yield rightRun rest =>
      have same := Result.ok_injective (returned.symm.trans rightRun)
      have sameItem := Option.some.inj (congrArg Prod.fst same)
      cases sameItem
      cases congrArg Prod.snd same
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

theorem run_bounds (valid : start.offset.val ≤ start.data.val.length) (run : Run start items final) :
    final.data = start.data ∧ final.msb_first = start.msb_first ∧
      final.offset.val = start.data.val.length ∧ items.length ≤ start.data.val.length - start.offset.val := by
  induction run with
  | stop returned =>
    obtain ⟨data, order, _, _, cursor⟩ := next_return_bounds _ _ none valid returned
    exact ⟨data, order, cursor, Nat.zero_le _⟩
  | yield returned _ ih =>
    obtain ⟨data, order, _, upper, progress⟩ :=
      next_return_bounds _ _ (some _) valid returned
    obtain ⟨restData, restOrder, arrived, count⟩ := ih (by rwa [← data] at upper)
    refine ⟨restData.trans data, restOrder.trans order, arrived.trans (congrArg (fun bytes : Slice U8 => bytes.val.length) data), ?_⟩
    simp only [List.length_cons]
    rw [data] at count
    omega

theorem iterate (returns : ∀ state : DataRecords, state.offset.val ≤ state.data.val.length →
      next state ⦃ fun (item, after) => ReturnBounds state after item ⦄)
    (state : DataRecords) (valid : state.offset.val ≤ state.data.val.length) :
    ∃ items final, Run state items final := by
  have checked := returns state valid
  cases returned : next state with
  | vis _ _ => simp [returned] at checked
  | div => simp [returned] at checked
  | ret pair =>
    obtain ⟨item, after⟩ := pair
    rw [returned, spec_ok] at checked
    cases item with
    | none => exact ⟨[], after, Run.stop returned⟩
    | some item =>
      obtain ⟨data, _, _, upper, progress⟩ := checked
      have shorter : after.data.val.length - after.offset.val < state.data.val.length - state.offset.val := by
        rw [data]
        omega
      obtain ⟨items, final, rest⟩ := iterate returns after (by rwa [data])
      exact ⟨item :: items, final, Run.yield returned rest⟩
termination_by state.data.val.length - state.offset.val

#print axioms run_unique
#print axioms run_bounds

end ProductionIteratorRun
