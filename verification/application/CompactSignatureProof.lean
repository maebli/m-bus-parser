import CompactSignature
import CrcPolynomial
import Mathlib.Data.Nat.Bitwise

open Aeneas Aeneas.Std Result WP CrcPolynomial m_bus_application_layer.compact

namespace CompactSignature

private theorem highBit (word : U16) : (word.val &&& 32768 ≠ 0) ↔ word.bv.msb = true := by
  change (word.val &&& 2^15 ≠ 0) ↔ word.bv.msb = true
  rw [Nat.and_two_pow]
  change (word.val.testBit 15).toNat * 32768 ≠ 0 ↔ word.val.testBit 15 = true
  cases word.val.testBit 15 <;> decide

private theorem bits_correct (state : U16) :
    format_signature_loop0_loop0 ⟨0#i32, 8#i32⟩ state ⦃ out => out.bv = polynomialByte state.bv ⦄ := by
  unfold format_signature_loop0_loop0
  apply loop.spec_decr_nat
    (fun (range, _) => (range.end.val - range.start.val).toNat)
    (fun (range, val) => polynomialBit^[(range.end.val - range.start.val).toNat] val.bv = polynomialByte state.bv)
  · rintro ⟨range, val⟩ invariant
    dsimp only at invariant ⊢
    unfold format_signature_loop0_loop0.body
    apply spec_bind (signedRange range)
    rintro ⟨which, next⟩ ⟨outcome, last⟩
    by_cases more : range.start.val < range.end.val
    · simp [more] at outcome
      rw [outcome.1]
      have remaining : (range.end.val - range.start.val).toNat =
          (next.end.val - next.start.val).toNat + 1 := by rw [last, outcome.2]; omega
      rw [remaining, Function.iterate_succ_apply] at invariant
      simp [lift, UScalar.eq_equiv]
      by_cases clear : val.val &&& 32768 = 0
      · have bit : val.bv.msb = false := by simpa [highBit] using not_not_intro clear
        simp [clear]
        step
        refine ⟨?_, by rw [last, outcome.2]; omega, more⟩
        simpa [polynomialBit, bit, crc1_post1] using invariant
      · have bit := (highBit val).mp clear
        simp [clear]
        step
        refine ⟨?_, by rw [last, outcome.2]; omega, more⟩
        simpa [polynomialBit, bit, i1_post1] using invariant
    · simp [more] at outcome
      rw [outcome.1]
      have ended : (range.end.val - range.start.val).toNat = 0 := by omega
      simpa [spec_ok, ended] using invariant
  · rfl

def updateByte (state : BitVec 16) (byte : U8) : BitVec 16 :=
  polynomialByte (state ^^^ (byte.bv.setWidth 16 <<< 8))

private theorem bytes_correct (iter : core.slice.iter.Iter U8) (initial : U16) :
    format_signature_loop0 iter initial ⦃ out => out.bv = (iter.slice.val.drop iter.i).foldl updateByte initial.bv ⦄ := by
  unfold format_signature_loop0
  apply loop.spec_decr_nat
    (fun (it, _) => it.slice.val.length - it.i)
    (fun (it, value) => (it.slice.val.drop it.i).foldl updateByte value.bv =
      (iter.slice.val.drop iter.i).foldl updateByte initial.bv)
  · rintro ⟨it, value⟩ invariant
    dsimp only at invariant ⊢
    unfold format_signature_loop0.body core.slice.iter.IteratorSliceIter.next
    split
    · rename_i within
      have inside : it.i < it.slice.val.length := by simpa using within
      rw [List.drop_eq_getElem_cons inside] at invariant
      simp [lift]
      step
      apply spec_bind (bits_correct _)
      intro updated valid
      apply (spec_ok _).2
      refine ⟨?_, by dsimp only; omega⟩
      simp only [List.foldl_cons] at invariant
      have shift : i1.bv = (it.slice.val[it.i]).bv.setWidth 16 <<< 8 := i1_post1
      have encoded : updated.bv = updateByte value.bv it.slice.val[it.i] := by
        calc updated.bv = polynomialByte ((value ^^^ i1).bv) := valid
             _ = polynomialByte (value.bv ^^^ i1.bv) := rfl
             _ = updateByte value.bv it.slice.val[it.i] :=
               congrArg (fun bits => polynomialByte (value.bv ^^^ bits)) shift
      simpa only [encoded] using invariant
    · rename_i finished
      have ended : it.slice.val.length ≤ it.i := by simpa using finished
      simpa [spec_ok, List.drop_eq_nil_of_le ended] using invariant
  · rfl

def signature (bytes : List U8) : BitVec 16 := ~~~(bytes.foldl updateByte 0)

theorem signature_correct (input : Slice U8) :
    format_signature input ⦃ out => out.bv = signature input.val ⦄ := by
  unfold format_signature
  simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  apply spec_bind (bytes_correct _ _)
  intro computed valid
  simp [spec_ok, signature, valid]

#print axioms signature_correct

end CompactSignature
