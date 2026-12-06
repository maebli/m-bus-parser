import BinaryInteger
import IntegerWireMath

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace BinaryField

private theorem loop_correct (data : Slice U8) (width : Usize) (fits : width.val ≤ data.val.length) :
    data_information.binary_integer_loop data width 0#u64 ⦃ word =>
      word.bv = littleEndian (data.val.take width.val) ⦄ := by
  unfold data_information.binary_integer_loop
  apply loop.spec_decr_nat (fun state => state.1.val)
    (fun (index, value) => index.val ≤ data.val.length ∧
      (data.val.take index.val).foldr appendOctet value.bv = littleEndian (data.val.take width.val))
  · rintro ⟨index, value⟩ ⟨inside, packed⟩
    unfold data_information.binary_integer_loop.body
    dsimp only at inside packed ⊢
    by_cases empty : index.val = 0
    · have done : ¬0#usize < index := by scalar_tac
      simpa [done, spec_ok, empty] using packed
    · have more : 0#usize < index := by scalar_tac
      simp [more, lift]
      step
      step
      step
      have previous : index1.val + 1 = index.val := by omega
      have indexFits : index1.val < data.val.length := by omega
      have prefixBytes : data.val.take index.val = data.val.take index1.val ++ [i1] := by
        rw [← previous, List.take_succ_eq_append_getElem indexFits, ← i1_post]
      have nextWord : (i ||| core.convert.num.FromU64U8.from i1).bv = appendOctet i1 value.bv := by
        simp [appendOctet, i_post1]
      rw [prefixBytes, List.foldr_append] at packed
      refine ⟨by omega, ?_, by omega⟩
      simpa only [nextWord, List.foldr_cons, List.foldr_nil] using packed
  · exact ⟨fits, rfl⟩

def outcome (wire : List U8) (size : Nat) :
    core.result.Result (I64 × Usize) variable_user_data.DataRecordError → Prop
  | .Err .InsufficientData => wire.length < size
  | .Err _ => False
  | .Ok (value, consumed) => size ≤ wire.length ∧ consumed.val = size ∧
    value.val = mathematicalValue (wire.take (min size 8))

theorem binary_integer_correct (data : Slice U8) (size : Usize) :
    data_information.binary_integer data size ⦃ outcome data.val size.val ⦄ := by
  unfold data_information.binary_integer
  dsimp only
  split
  · simp [spec_ok, outcome, show data.val.length < size.val by scalar_tac]
  · have fits : size.val ≤ data.val.length := by scalar_tac
    by_cases empty : size.val = 0
    · have zero : size = 0#usize := by scalar_tac
      simp [zero, spec_ok, outcome, mathematicalValue, magnitude]
    · have notZero : size ≠ 0#usize := by scalar_tac
      simp [notZero, lift]
      have chosen : (core.cmp.impls.OrdUsize.min size 8#usize).val = min size.val 8 := by
        by_cases small : size.val ≤ 8
        · simp [core.cmp.impls.OrdUsize.min, small, Nat.not_lt_of_ge small]
        · simp [core.cmp.impls.OrdUsize.min, min_def, small, Nat.lt_of_not_ge small]
      apply spec_bind (loop_correct data _ (by rw [chosen]; exact (Nat.min_le_left _ _).trans fits))
      intro word packed
      step
      step
      step
      step
      have width : (data.val.take (min size.val 8)).length = min size.val 8 := by
        simp [Nat.min_eq_left ((Nat.min_le_left _ _).trans fits)]
      have cast : (UScalar.hcast .I64 i2).bv = i2.bv := by simp [UScalar.hcast_bv_eq]
      refine ⟨fits, rfl, ?_⟩
      change signed.bv.toInt = mathematicalValue _
      rw [← signedInteger_value _ (by simp [width])]
      simpa only [cast, i2_post1, packed, chosen, shift_post, i1_post, signedInteger, width] using
        congrArg (fun bits : BitVec 64 => bits.toInt) signed_post1

#print axioms signedInteger_value
#print axioms binary_integer_correct

end BinaryField
