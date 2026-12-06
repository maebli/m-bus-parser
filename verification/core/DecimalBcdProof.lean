import Mode5Iv

open Aeneas Aeneas.Std Result WP m_bus_core

namespace DecimalBcd

def digitPair (number : Nat) : Nat :=
  16 * ((number / 10) % 10) + number % 10

def packedBytes : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, number => digitPair number :: packedBytes count (number / 100)

@[simp] theorem packedBytes_length (count number : Nat) :
    (packedBytes count number).length = count := by
  induction count generalizing number with
  | zero => rfl
  | succ count ih => simp [packedBytes, ih]

theorem packedBytes_at (count index number : Nat) (fits : index < count) :
    (packedBytes count number)[index]'(by simpa using fits) =
      digitPair (number / (100 ^ index)) := by
  induction index generalizing count number with
  | zero =>
    cases count with
    | zero => omega
    | succ count => simp [packedBytes]
  | succ index ih =>
    cases count with
    | zero => omega
    | succ count =>
      change (packedBytes count (number / 100))[index]'(by simp; omega) = _
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_comm 100]

private theorem loop_correct (count : Nat) (value : U32) (iter : core.slice.iter.IterMut U8)
    (back : core.slice.iter.IterMut U8 → core.slice.iter.IterMut U8)
    (fits : iter.i + count = iter.slice.val.length) :
    decryption.decimal_to_bcd_loop iter back value ⦃ result =>
      ∃ updated, result = back updated ∧
        updated.slice.val.map (fun byte => byte.val) =
          (iter.slice.val.take iter.i).map (fun byte => byte.val) ++ packedBytes count value.val ⦄ := by
  induction count generalizing iter back value with
  | zero =>
    have consumed : iter.i = iter.slice.val.length := by omega
    unfold decryption.decimal_to_bcd_loop
    rw [loop.eq_1]
    have inactive : ¬iter.i < iter.slice.val.length := by simp [consumed]
    simp [decryption.decimal_to_bcd_loop.body, core.slice.iter.IteratorIterMut.next, inactive, spec_ok]
    exact ⟨iter, rfl, by simp [packedBytes, consumed]⟩
  | succ count ih =>
    have inside : iter.i < iter.slice.val.length := by omega
    unfold decryption.decimal_to_bcd_loop
    rw [loop.eq_1]
    simp [decryption.decimal_to_bcd_loop.body, core.slice.iter.IteratorIterMut.next, inside, lift]
    step as ⟨low, lowVal⟩
    step as ⟨upperDigits, upperDigitsVal⟩
    step as ⟨high, highVal⟩
    step as ⟨rest, restVal⟩
    step as ⟨shifted, shiftedVal, _shiftedBits⟩
    let byte := shifted ||| UScalar.cast .U8 low
    have castLow : (UScalar.cast .U8 low).val = low.val := by
      rw [UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    have castHigh : (UScalar.cast .U8 high).val = high.val := by
      rw [UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    have shiftedExact : shifted.val = high.val <<< 4 := by
      rw [shiftedVal, castHigh, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq, U8.size_eq]
      change high.val * 16 < 256
      omega
    have byteVal : byte.val = digitPair value.val := by
      unfold byte digitPair
      rw [UScalar.val_or, shiftedExact, castLow, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
        Nat.shiftLeft_eq, lowVal, highVal, upperDigitsVal]
      omega
    have remainingDigits : rest.val = value.val / 100 := by
      rw [restVal, upperDigitsVal, Nat.div_div_eq_div_mul]
    let next := { iter with i := iter.i + 1 }
    let save (updated : core.slice.iter.IterMut U8) :=
      { updated with slice := updated.slice.setAtNat iter.i byte }
    have proof : decryption.decimal_to_bcd_loop next (fun updated => back (save updated)) rest ⦃ result =>
        ∃ updated, result = back updated ∧
          updated.slice.val.map (fun byte => byte.val) =
            (iter.slice.val.take iter.i).map (fun byte => byte.val) ++ packedBytes (count + 1) value.val ⦄ := by
      apply spec_mono (ih rest next (fun updated => back (save updated)) (by dsimp [next]; omega))
      rintro result ⟨updated, rfl, encoded⟩
      refine ⟨save updated, rfl, ?_⟩
      have saved : (save updated).slice.val = updated.slice.val.set iter.i byte := by
        simp only [save, Slice.setAtNat, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse]
      rw [saved, List.map_set, encoded, packedBytes, remainingDigits]
      change ((iter.slice.val.take (iter.i + 1)).map (fun byte => byte.val) ++
        packedBytes count (value.val / 100)).set iter.i byte.val = _
      rw [List.take_succ_eq_append_getElem inside, List.map_append, List.append_assoc,
        List.set_append_right _ _ (by simp)]
      simp [Nat.min_eq_left (by omega : iter.i ≤ iter.slice.val.length), byteVal]
    simpa [decryption.decimal_to_bcd_loop, decryption.decimal_to_bcd_loop.body,
      core.slice.iter.IteratorIterMut.next, next, save, byte, lift] using proof

theorem decimal_to_bcd_correct (value : U32) :
    decryption.decimal_to_bcd value ⦃ digits =>
      digits.val.map (fun byte => byte.val) = packedBytes 4 value.val ⦄ := by
  unfold decryption.decimal_to_bcd
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, bind_ok]
  apply spec_bind (loop_correct 4 value _ id (by simp))
  rintro updated ⟨result, rfl, bytes⟩
  have digits : updated.slice.val.map (fun byte => byte.val) = packedBytes 4 value.val := by
    simpa using bytes
  have length : updated.slice.val.length = (4#usize).val := by
    simpa using congrArg List.length digits
  simp [spec_ok, Array.from_slice_val _ _ length, digits]

theorem decimal_to_bcd_value (value : U32) :
    ∃ digits, decryption.decimal_to_bcd value = ok digits ∧
      digits.val.map (fun byte => byte.val) = packedBytes 4 value.val := by
  have checked := decimal_to_bcd_correct value
  generalize h : decryption.decimal_to_bcd value = result at checked ⊢
  cases result <;> simp_all [spec_ok, spec_vis, spec_div]

#print axioms decimal_to_bcd_correct

end DecimalBcd
