import ProductionBcdOrderedProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def fastAgrees (input : List U8) (lsbOrder : Bool) (byteCount : Nat)
    (sign : Int) (decoded : core.result.Result Data DataRecordError) : Prop :=
  if byteCount ≤ input.length then
    let segment := input.take byteCount
    let expected := magnitude (if lsbOrder then segment else segment.reverse)
    match decoded with
    | .Err error => .Err error = expected
    | .Ok value =>
      ∃ mag : U64, ∃ negative : Bool, ∃ effectiveSign : I32,
        .Ok (mag.val, negative) = expected ∧
        effectiveSign.val = (if negative then -sign else sign) ∧
        value.size.val = byteCount ∧ value.value = some (.Number (bcdSignedNumber mag effectiveSign))
  else decoded = .Err .InsufficientData

set_option maxHeartbeats 3000000 in
theorem fast_correct (data : Slice U8) (digits : Usize) (sign : I32) (lsbOrder : Bool)
    (short : digits.val ≤ 15) (even : digits.val % 2 = 0) (safeSign : sign ≠ IScalar.min .I32) :
    bcd_to_value_internal data digits sign lsbOrder
      ⦃ fastAgrees data.val lsbOrder (digits.val / 2) sign.val ⦄ := by
  unfold bcd_to_value_internal
  have within : ¬ 15#usize < digits := by
    change ¬ 15 < digits.val
    omega
  simp [within, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, even]
  step as ⟨byteCount, byteCountVal⟩
  have exactCount : byteCount.val = digits.val / 2 := by simpa using byteCountVal
  by_cases fits : digits.val / 2 ≤ data.val.length
  · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, exactCount, fits,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    let segment : Slice U8 := .from (data.val.take (digits.val / 2)) (by scalar_tac)
    have prefixBytes : segment.val = data.val.take (digits.val / 2) := by simp [segment]
    have prefixSize : segment.val.length = digits.val / 2 := by simp [prefixBytes, Nat.min_eq_left fits]
    apply spec_bind (ordered_exact segment lsbOrder (by omega))
    intro result validated
    rw [prefixBytes] at validated
    cases result with
    | Err error =>
      simpa [fastAgrees, fits,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok] using validated
    | Ok pair =>
      obtain ⟨magnitude, negative⟩ := pair
      have signSpec : (if negative then -. sign else ok sign)
          ⦃ effectiveSign => effectiveSign.val = (if negative then -sign.val else sign.val) ⦄ := by
        cases negative
        · simp [spec_ok]
        · change IScalar.neg sign ⦃ effectiveSign => effectiveSign.val = -sign.val ⦄
          exact IScalar.neg_step sign safeSign
      simp only [bind_ok]
      apply spec_bind signSpec
      intro effectiveSign exactSign
      simp only [proof_bcd_signed_number, bind_ok]
      apply spec_bind (UScalar.div_ceil.spec digits 2#usize (by decide))
      intro size sizeVal
      have exactSize : size.val = digits.val / 2 := by
        rw [sizeVal, Nat.ceilDiv_eq_add_pred_div]
        change (digits.val + 2 - 1) / 2 = _
        omega
      apply (spec_ok _).2
      unfold fastAgrees
      rw [ite_eq_left fits]
      exact ⟨magnitude, negative, effectiveSign, validated, exactSign, exactSize, rfl⟩
  · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, exactCount, fits,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, fastAgrees, spec_ok]

theorem floating_route (data : Slice U8) (digits : Usize) (sign : I32) (lsbOrder : Bool)
    (slow : 15 < digits.val ∨ digits.val % 2 ≠ 0) :
    bcd_to_value_internal data digits sign lsbOrder =
      bcd_to_value_floating data digits sign lsbOrder := by
  by_cases long : 15#usize < digits
  · simp [bcd_to_value_internal, long]
  · have short : digits.val ≤ 15 := by
      change ¬ 15 < digits.val at long
      omega
    have odd : digits.val % 2 ≠ 0 := slow.resolve_left (Nat.not_lt_of_ge short)
    simp [bcd_to_value_internal, long, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, odd]

def fixedDigits : DataFieldCoding → Option Usize
  | .BCD2Digit => some 2#usize
  | .BCD4Digit => some 4#usize
  | .BCD6Digit => some 6#usize
  | .BCD8Digit => some 8#usize
  | .BCDDigit12 => some 12#usize
  | _ => none

private theorem fixed_route (coding : DataFieldCoding) (n : Usize) (input : Slice U8) (order : Bool)
    (fixed : fixedDigits coding = some n) :
    coding.parse_with_order input order = bcd_to_value_internal input n 1#i32 order ∧
      n.val ≤ 15 ∧ n.val % 2 = 0 := by
  cases coding <;> simp [fixedDigits] at fixed <;> subst n <;>
    simp [DataFieldCoding.parse_with_order]

theorem fixed_ordered (coding : DataFieldCoding) (digits : Usize) (input : Slice U8) (order : Bool)
    (fixed : fixedDigits coding = some digits) :
    coding.parse_with_order input order ⦃ fastAgrees input.val order (digits.val / 2) 1 ⦄ := by
  obtain ⟨route, short, even⟩ := fixed_route coding digits input order fixed
  rw [route]
  exact fast_correct input digits 1#i32 order short even (by scalar_tac)

#print axioms fixed_ordered

#print axioms fast_correct
#print axioms floating_route
end ProductionBcd

namespace ProductionBcdRecord

def number (mag : Nat) (negative : Bool) : Float :=
  let sign : Int := if negative then -1 else 1
  if mag = 0 then 0.0 else mag.toUInt64.toFloat * sign.toInt64.toFloat

private theorem append_bound (bytes : List U8) (start result power : Nat)
    (fits : start < 100 ^ power) (decoded : ProductionBcd.appendAll bytes start = .Ok result) :
    result < 100 ^ (power + bytes.length) := by
  induction bytes generalizing start power with
  | nil =>
    simp [ProductionBcd.appendAll] at decoded
    simpa [← decoded] using fits
  | cons byte tail ih =>
    unfold ProductionBcd.appendAll at decoded
    cases ran : ProductionBcd.appendPair start byte with
    | Err err => simp [ran] at decoded
    | Ok next =>
      simp only [ran] at decoded
      have step := ProductionBcd.appendPair_bound _ _ _ ran
      have below : next < 100 ^ (power + 1) := by rw [Nat.pow_succ]; omega
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih next (power + 1) below decoded

theorem integer_bound (bytes : List U8) (mag : Nat) (negative : Bool)
    (decoded : ProductionBcd.magnitude bytes = .Ok (mag, negative)) :
    mag < 100 ^ bytes.length := by
  cases bytes with
  | nil =>
    simp [ProductionBcd.magnitude] at decoded
    rw [decoded.1]
    decide
  | cons byte tail =>
    unfold ProductionBcd.magnitude at decoded
    cases first : ProductionBcd.firstPair byte with
    | Err err => simp [first] at decoded
    | Ok pair =>
      rcases pair with ⟨start, sign⟩
      simp only [first] at decoded
      cases ran : ProductionBcd.appendAll tail start with
      | Err err => simp [ran] at decoded
      | Ok result =>
        simp [ran] at decoded
        obtain ⟨same, _⟩ := decoded
        have low : start < 100 ^ 1 := ProductionBcd.firstPair_bound _ _ _ first
        simpa [same, Nat.add_comm] using append_bound tail start result 1 low ran

end ProductionBcdRecord
