import ProductionBcdIteratorProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

private def forward (it : core.slice.iter.Iter U8) : List U8 := it.slice.val.drop it.i

private theorem forward_law : NextLaw (core.iter.traits.iterator.IteratorSliceIter U8) forward := by
  intro it
  change ∃ next, core.slice.iter.IteratorSliceIter.next it = _ ∧ _
  unfold core.slice.iter.IteratorSliceIter.next
  split
  next valid =>
    refine ⟨⟨it.slice, it.i+1⟩, ?_, ?_⟩
    · have bound : it.i < it.slice.val.length := valid
      simp [forward, List.getElem?_eq_getElem bound]
      rfl
    · exact List.drop_add_one_eq_tail_drop
  next exhausted =>
    have empty : forward it = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt exhausted)
    refine ⟨it, ?_, ?_⟩ <;> simp [empty]

private abbrev reverseImpl :=
  m_bus_application_layer.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)

private def backward (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter U8)) :=
  (forward it.iter).reverse

private theorem backward_law : NextLaw reverseImpl backward := by
  intro it
  change ∃ next, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ it = _ ∧ _
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  unfold m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
  dsimp only
  unfold core.slice.iter.IteratorSliceIter.next_back
  split
  next valid =>
    simp only [bind_ok]
    refine ⟨⟨⟨Slice.from (it.iter.slice.val.take (it.iter.slice.val.length - 1)) (by scalar_tac), it.iter.i⟩⟩, ?_, ?_⟩
    · simp [backward, forward, List.getLast?_eq_getElem?]
      have idx : it.iter.i + (it.iter.slice.val.length - it.iter.i - 1) = it.iter.slice.val.length - 1 := by omega
      rw [idx, List.getElem?_eq_getElem (by omega)]
      rfl
    · simp [backward, forward, List.drop_take, List.tail_reverse, List.dropLast_eq_take]
      omega
  next exhausted =>
    have empty : forward it.iter = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt exhausted)
    refine ⟨it, ?_, ?_⟩ <;> simp [backward, empty]

theorem ordered_exact (wire : Slice U8) (lsbOrder : Bool) (short : wire.val.length ≤ 9) :
    proof_ordered_bcd_magnitude wire lsbOrder ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok (total, negative) => .Ok (total.val, negative)) =
      magnitude (if lsbOrder then wire.val else wire.val.reverse) ⦄ := by
  cases lsbOrder
  · simp only [proof_ordered_bcd_magnitude, Bool.false_eq_true, ↓reduceIte, core.slice.Slice.iter,
      bind_ok, core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
    exact iterator_exact _ backward backward_law ⟨⟨wire, 0⟩⟩ wire.val false short (by simp [backward, forward])
  · simp only [proof_ordered_bcd_magnitude, ↓reduceIte, core.slice.Slice.iter, bind_ok]
    exact iterator_exact _ forward forward_law _ wire.val true short (by simp [forward])

#print axioms ordered_exact
end ProductionBcd
