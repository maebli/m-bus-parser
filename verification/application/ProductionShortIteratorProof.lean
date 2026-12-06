import ProductionShortApplicationProof
import ProductionPublicDispatchProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open ProductionShortApplication

namespace ProductionShortIterator

private def remaining (iter : SkipBytes) : List U8 :=
  iter.iter.slice.val.drop (iter.iter.i + iter.n.val)

private theorem skipped_next (iter : SkipBytes) :
    nextByte iter ⦃ fun (byte, after) => byte = (remaining iter).head? ∧
      remaining after = (remaining iter).drop 1 ⦄ := by
  obtain ⟨⟨slice, i⟩, skip⟩ := iter
  by_cases pending : 0#usize < skip
  · simp only [nextByte, core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next,
      pending, ↓reduceIte, m_bus_application_layer.core.intrinsics.cold_path, bind_ok,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.nth, TrustedRustStdModel.sliceNth]
    split
    · rename_i empty
      simp [remaining, List.head?_drop, empty, spec_ok, List.drop_drop]
      have past := List.getElem?_eq_none_iff.mp empty
      omega
    · rename_i value read
      simp [remaining, List.head?_drop, read, spec_ok, List.drop_drop]
  · have zero : skip = 0#usize := UScalar.eq_of_val_eq (by change skip.val = 0; change ¬ 0 < skip.val at pending; omega)
    subst skip
    simp only [nextByte, core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next]
    simp [core.slice.iter.IteratorSliceIter.next,
      remaining, List.head?_drop, List.drop_drop]
    split <;> simp_all [spec_ok]
    · rfl
    · omega

def contract : IteratorContract where
  remaining iter tail := remaining iter = tail
  start data count := by simp [skipBytes, core.iter.traits.iterator.Iterator.skip.default, remaining, spec_ok]
  next iter tail rep := by simpa [← rep] using skipped_next iter

theorem public_correct (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : ShortCI ci) (wire : data.val = ci :: tail) :
    UserDataBlock.parse data strict ⦃ agrees ci (data.val.drop (headerStart ci).val) ⦄ :=
  ProductionShortApplication.public_correct contract data strict ci tail supported wire
    (ProductionPublicDispatch.first_byte data) (ProductionPublicDispatch.authentication_marker data)

#print axioms skipped_next
#print axioms public_correct
end ProductionShortIterator
