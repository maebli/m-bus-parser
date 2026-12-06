import ProductionBcdFastProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def digitIndex (count position : Nat) (lsbOrder : Bool) : Nat :=
  (if lsbOrder then count - position - 1 else position) / 2

def nibble (byte : U8) (position : Nat) : Nat :=
  if position % 2 = 0 then byte.val % 16 else byte.val / 16

def floatingScan (wire : List U8) (count : Nat) (lsbOrder : Bool) (remaining position : Nat)
    (value weight : Float) : core.result.Result (Float × Bool) DataRecordError :=
  match remaining with
  | 0 => .Ok (value, false)
  | rest + 1 =>
    let byte := wire[digitIndex count position lsbOrder]?.getD 0#u8
    let digit := nibble byte position
    if digit = 15 ∧ position + 1 = count then .Ok (value, true)
    else if digit < 10 then
      floatingScan wire count lsbOrder rest (position + 1) (bcdAccumulate value weight digit) (weight * 10.0)
    else .Err invalid

private theorem digit_index_correct (count position : Usize) (lsbOrder : Bool)
    (inside : position.val < count.val) :
    (if lsbOrder then do
      let left ← count - position
      let last ← left - 1#usize
      last / 2#usize
    else position / 2#usize)
      ⦃ index => index.val = digitIndex count.val position.val lsbOrder ⦄ := by
  cases lsbOrder <;> simp [digitIndex]
  · step
    simp_all
  · step
    step
    step
    simp_all

private theorem nibble_correct (byte : U8) (position parity : Usize)
    (remainder : parity.val = position.val % 2) :
    (if parity = 0#usize then Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand byte 15#u8 else do
      let high ← Shared0U8.Insts.CoreOpsBitShrI32U8.shr byte 4#i32
      ok (high &&& 15#u8)) ⦃ digit => digit.val = nibble byte position.val ⦄ := by
  have masked (number : U8) : (number &&& 15#u8).val = number.val % 16 := by
    exact Nat.and_two_pow_sub_one_eq_mod number.val 4
  have even : parity = 0#usize ↔ position.val % 2 = 0 :=
    ⟨fun eq => by simpa [eq] using remainder.symm,
     fun eq => UScalar.eq_of_val_eq (by simp [remainder, eq])⟩
  by_cases zero : position.val % 2 = 0
  · simp [even, zero, Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, nibble, spec_ok]
    rw [Nat.and_comm]
    exact masked byte
  · simp [even, zero, Shared0U8.Insts.CoreOpsBitShrI32U8.shr, nibble]
    step as ⟨high, bits, _⟩
    have highValue : high.val = byte.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using bits
    have bound : byte.val < 256 := by scalar_tac
    rw [masked, Nat.mod_eq_of_lt (by omega), highValue]

set_option maxHeartbeats 3000000 in
theorem floating_digits (data : Slice U8) (count : Usize) (order : Bool)
    (rest : Nat) (i : Usize) (value weight : Float)
    (extent : i.val + rest = count.val) (enough : (count.val + 1) / 2 ≤ data.val.length) :
    proof_bcd_digits data count order i value weight
      ⦃ out => out = floatingScan data.val count.val order rest i.val value weight ⦄ := by
  induction rest generalizing i value weight with
  | zero =>
    have done : i = count := UScalar.eq_of_val_eq (by omega)
    rw [proof_bcd_digits]
    simp [done, floatingScan, spec_ok]
  | succ rest ih =>
    have inside : i.val < count.val := by omega
    have unfinished : i ≠ count := fun eq => by simp [eq] at inside
    rw [proof_bcd_digits]
    simp only [unfinished, ↓reduceIte]
    apply spec_bind (digit_index_correct count i order inside)
    intro index atIndex
    have inBounds : index.val < data.val.length := by
      cases order <;> simp [digitIndex] at atIndex <;> omega
    let byte : U8 := data.val[index.val]
    have source : data.val[digitIndex count.val i.val order]?.getD 0#u8 = byte := by
      rw [← atIndex]
      simp [byte, inBounds]
    simp [core.slice.Slice.get, inBounds,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨parity, parityVal⟩
    apply spec_bind (nibble_correct byte i parity (by simpa using parityVal))
    intro digit decoded
    rw [floatingScan, source]
    simp only [← decoded]
    by_cases marker : digit = 15#u8
    · simp only [marker, ↓reduceIte]
      step as ⟨last, lastVal⟩
      have isLast : i = last ↔ i.val + 1 = count.val := by
        constructor
        · intro eq
          rw [eq]
          omega
        · intro eq
          exact UScalar.eq_of_val_eq (by omega)
      by_cases lastDigit : i.val + 1 = count.val <;> simp [isLast, lastDigit, invalid, spec_ok]
    · have nonmarker : digit.val ≠ 15 := fun eq => marker (UScalar.eq_of_val_eq eq)
      by_cases valid : digit.val < 10
      · have allowed : ¬ 9 < digit.val := by omega
        simp only [marker, nonmarker, false_and, ↓reduceIte, valid, allowed,
          proof_bcd_accumulate, bind_ok]
        step as ⟨next, nextVal⟩
        have nextPos : next.val = i.val + 1 := by simpa using nextVal
        rw [← nextPos]
        exact ih next _ _ (by omega)
      · have invalidDigit : 9 < digit.val := by omega
        simp [marker, nonmarker, valid, invalidDigit, invalid, spec_ok]

def floatingAgrees (wire : List U8) (count : Nat) (order : Bool) (sign : Int)
    (out : core.result.Result Data DataRecordError) : Prop :=
  let size := (count + 1) / 2
  if size ≤ wire.length then
    match floatingScan wire count order count 0 0.0 1.0 with
    | .Err error => out = .Err error
    | .Ok (value, negative) =>
      ∃ (effective : I32) (decoded : Data), out = .Ok decoded ∧
        effective.val = (if negative then -sign else sign) ∧
        decoded.size.val = size ∧ decoded.value = some (.Number (bcdFloatSign value effective))
  else out = .Err .InsufficientData

theorem floating_correct (data : Slice U8) (count : Usize) (sign : I32) (order : Bool)
    (safeSign : sign ≠ IScalar.min .I32) :
    bcd_to_value_floating data count sign order ⦃ floatingAgrees data.val count.val order sign.val ⦄ := by
  unfold bcd_to_value_floating
  apply spec_bind (UScalar.div_ceil.spec count 2#usize (by decide))
  intro size hSize
  have width : size.val = (count.val + 1) / 2 := by
    rw [hSize, Nat.ceilDiv_eq_add_pred_div]
    change (count.val + 2 - 1) / 2 = _
    omega
  by_cases fits : (count.val + 1) / 2 ≤ data.val.length
  · have full : ¬ data.len < size := by change ¬ data.val.length < size.val; omega
    simp only [full, ↓reduceIte, proof_bcd_start, bind_ok]
    apply spec_bind (floating_digits data count order count.val 0#usize 0.0 1.0 (by simp) fits)
    intro output checked
    change output = floatingScan data.val count.val order count.val 0 0.0 1.0 at checked
    unfold floatingAgrees
    simp only [fits, ↓reduceIte, ← checked]
    cases output with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
    | Ok pair =>
      rcases pair with ⟨value, negative⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have effective : (if negative then -. sign else ok sign)
          ⦃ result => result.val = if negative then -sign.val else sign.val ⦄ := by
        cases negative
        · simp [spec_ok]
        · exact IScalar.neg_step sign safeSign
      apply spec_bind effective
      intro signed correct
      simp only [proof_bcd_float_sign, bind_ok, spec_ok]
      exact ⟨signed, _, rfl, correct, width, rfl⟩
  · have missing : data.len < size := by change data.val.length < size.val; omega
    simp [missing, floatingAgrees, fits, spec_ok]

theorem decoder_correct (data : Slice U8) (count : Usize) (sign : I32) (order : Bool)
    (publicSign : sign = 1#i32 ∨ sign.val = -1) :
    bcd_to_value_internal data count sign order ⦃ out =>
      if count.val ≤ 15 ∧ count.val % 2 = 0 then
        fastAgrees data.val order (count.val / 2) sign.val out
      else floatingAgrees data.val count.val order sign.val out ⦄ := by
  have safeSign : sign ≠ IScalar.min .I32 := by
    rcases publicSign with h | h
    · rw [h]; scalar_tac
    · rw [h]; scalar_tac
  by_cases fast : count.val ≤ 15 ∧ count.val % 2 = 0
  · simpa [fast] using fast_correct data count sign order fast.1 fast.2 safeSign
  · rw [floating_route data count sign order (by omega)]
    simpa [fast] using floating_correct data count sign order safeSign

#print axioms floating_digits
#print axioms floating_correct
#print axioms decoder_correct
end ProductionBcd
