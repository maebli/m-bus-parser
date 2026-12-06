import WiredRoot

open Aeneas Aeneas.Std Result WP
open m_bus_parser
open m_bus_parser.wired_mbus_link_layer

namespace WiredChecksum

def byteSum (bytes : List U8) : Nat :=
  (bytes.map UScalar.val).sum

private theorem checksumLoop_correct (iter : core.slice.iter.Iter U8) (sum : U8) :
    checksum_loop iter sum ⦃ result =>
      result.val = (sum.val + byteSum (iter.slice.val.drop iter.i)) % 256 ⦄ := by
  unfold checksum_loop
  apply loop.spec_decr_nat
    (fun (it, _) => it.slice.val.length - it.i)
    (fun (it, acc) =>
      (acc.val + byteSum (it.slice.val.drop it.i)) % 256 =
      (sum.val + byteSum (iter.slice.val.drop iter.i)) % 256)
  · rintro ⟨it, acc⟩ invariant
    dsimp only at invariant ⊢
    unfold checksum_loop.body core.slice.iter.IteratorSliceIter.next
    split
    · rename_i within
      have bound : it.i < it.slice.val.length := by simpa using within
      rw [List.drop_eq_getElem_cons bound] at invariant
      simp only [byteSum, List.map_cons, List.sum_cons] at invariant
      simp [lift, spec_ok, byteSum, show U8.size = 256 by simp [U8.size, U8.numBits],
        Nat.mod_add_mod, Nat.add_assoc] at invariant ⊢
      exact ⟨invariant, by omega⟩
    · rename_i pastEnd
      have bound : it.slice.val.length ≤ it.i := by simpa using pastEnd
      simp [List.drop_eq_nil_of_le bound, byteSum] at invariant
      simpa [spec_ok, byteSum] using invariant
  · rfl

@[step] theorem checksum_correct (payload : Slice U8) :
    checksum payload ⦃ result => result.val = byteSum payload.val % 256 ⦄ := by
  unfold checksum
  simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
    checksumLoop_correct ⟨payload, 0⟩ 0#u8

def specifiedOutcome (bytes : List U8) : core.result.Result Unit m_bus_core.FrameError :=
  if h : bytes.length < 2 then .Err .LengthShort
  else
    let index := bytes.length - 2
    let expected := bytes[index]'(by dsimp [index]; omega)
    let actual := U8.ofNatCore (byteSum (bytes.take index) % 256) (by apply Nat.mod_lt; decide)
    if expected = actual then .Ok () else .Err (.WrongChecksum expected actual)

theorem validateChecksum_correct (data : Slice U8) :
    validate_checksum data ⦃ result => result = specifiedOutcome data.val ⦄ := by
  unfold validate_checksum
  dsimp only
  split
  · simp [spec_ok, specifiedOutcome, show data.val.length < 2 by scalar_tac]
  · step
    step
    step
    step
    have indexEq : checksum_index.val = data.val.length - 2 := by simpa using checksum_index_post
    have actualEq : calculated_checksum = U8.ofNatCore
        (byteSum (data.val.take (data.val.length - 2)) % 256) (by apply Nat.mod_lt; decide) := by
      apply UScalar.eq_of_val_eq
      simpa [s_post, indexEq] using calculated_checksum_post
    subst checksum_byte calculated_checksum
    simp only [indexEq, specifiedOutcome, dite_eq_right (show ¬data.val.length < 2 by scalar_tac)]
    split <;> simp_all [spec_ok]

#print axioms validateChecksum_correct

end WiredChecksum
