import ProductionMarkerRecordProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open ProductionRecordIterator

namespace ProductionIteratorClosure

private theorem classify (byte : U8) (special : byte.val % 16 = 15) :
    ProductionMarkerRecord.Marker byte ∨ Skipped byte := by
  rcases byte with ⟨bits⟩
  change BitVec 8 at bits
  rcases bits with ⟨bits⟩
  change Fin 256 at bits
  fin_cases bits <;> first
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr (Or.inl rfl))
    | exact Or.inl (Or.inr (Or.inr rfl))
    | exact Or.inr ⟨rfl, Or.inl rfl⟩
    | exact Or.inr ⟨rfl, Or.inr rfl⟩
    | simp [UScalar.val] at special

theorem result_exists {α : Type} {program : Result α} {post : α → Prop}
    (checked : spec program post) : ∃ value, program = ok value ∧ post value := by
  cases program with
  | ret value => exact ⟨value, rfl, (spec_ok _).mp checked⟩
  | vis e k => exact False.elim ((spec_vis e k).mp checked)
  | div => exact False.elim (spec_div.mp checked)

private theorem marker_step (splitFirst : ProductionRecordScan.SplitLaw) (state : DataRecords)
    (inside : state.offset.val < state.data.val.length)
    (marker : ProductionMarkerRecord.Marker state.data.val[state.offset.val]) :
    next state ⦃ _ => True ⦄ := by
  let input := state.data.drop state.offset
  have wire : input.val = state.data.val[state.offset.val] ::
      state.data.val.drop (state.offset.val + 1) := by
    simp only [input, Slice.drop, Slice.from_val]
    exact List.drop_eq_getElem_cons inside
  obtain ⟨⟨item, count⟩, returned, _⟩ := result_exists
    (ProductionMarkerRecord.marker_returns splitFirst input _ _ wire marker state.msb_first)
  exact spec_mono (marker_forwards state inside _ rfl marker item count returned) (by simp)

theorem exhausted (state : DataRecords) (atEnd : state.data.val.length ≤ state.offset.val) :
    next state = ok (none, state) := by
  unfold next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1]
  simp [UScalar.lt_equiv, Nat.not_lt_of_ge atEnd]

theorem next_closes
    (splitFirst : ProductionRecordScan.SplitLaw)
    (ordinaryStep : ∀ (state : DataRecords) (inside : state.offset.val < state.data.val.length),
      state.data.val[state.offset.val].val % 16 ≠ 15 → next state ⦃ _ => True ⦄)
    (state : DataRecords) :
    next state ⦃ _ => True ⦄ := by
  by_cases inside : state.offset.val < state.data.val.length
  · by_cases special : state.data.val[state.offset.val].val % 16 = 15
    · rcases classify state.data.val[state.offset.val] special with marker | skipped
      · exact marker_step splitFirst state inside marker
      · have one : (1#usize).val = 1 := rfl
        have cap := state.data.property
        have fit : state.offset.val + (1#usize).val ≤ Usize.max := by omega
        obtain ⟨offset, added, sum⟩ := result_exists (Usize.add_spec fit)
        rw [skip_one state inside skipped offset added]
        have smaller : state.data.val.length - offset.val < state.data.val.length - state.offset.val := by omega
        exact next_closes splitFirst ordinaryStep { state with offset }
    · exact ordinaryStep state inside special
  · rw [exhausted state (Nat.le_of_not_gt inside)]
    exact (spec_ok _).mpr trivial
termination_by state.data.val.length - state.offset.val

end ProductionIteratorClosure
