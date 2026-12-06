import ProjectedBcd.Funs

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def invalid : DataRecordError := .DataInformationError .InvalidValueInformation

def firstPair (byte : U8) : core.result.Result (Nat × Bool) DataRecordError :=
  let high := byte.val / 16
  let low := byte.val % 16
  if high = 15 then
    if low ≤ 9 then .Ok (low, true) else .Err invalid
  else
    if high ≤ 9 ∧ low ≤ 9 then .Ok (high * 10 + low, false) else .Err invalid

theorem first_exact (byte : U8) :
    proof_first_bcd_byte byte ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok (value, negative) => .Ok (value.val, negative)) = firstPair byte ⦄ := by
  unfold proof_first_bcd_byte firstPair
  step as ⟨high, highBits, _⟩
  have highVal : high.val = byte.val / 16 := by
    simpa [Nat.shiftRight_eq_div_pow] using highBits
  have lowVal : (byte &&& 15#u8).val = byte.val % 16 := by
    change byte.val &&& (2^4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [lift, bind_ok]
  have highBad : 9#u8 < high ↔ 9 < byte.val / 16 := by
    change 9 < high.val ↔ _
    rw [highVal]
  have lowBad : 9#u8 < (byte &&& 15#u8) ↔ 9 < byte.val % 16 := by
    change 9 < (byte &&& 15#u8).val ↔ _
    rw [lowVal]
  have sign : high = 15#u8 ↔ byte.val / 16 = 15 := by
    constructor
    · intro eq
      simp [eq] at highVal
      omega
    · intro eq
      exact UScalar.eq_of_val_eq (by simp [highVal, eq])
  by_cases low : 9 < byte.val % 16
  · simp [lowBad, low, Nat.not_le_of_lt low, invalid, spec_ok,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]
  by_cases marked : byte.val / 16 = 15
  · simp [lowBad, low, highBad, sign, marked, Nat.le_of_not_gt low, lowVal, spec_ok]
  by_cases bad : 9 < byte.val / 16
  · simp [lowBad, low, highBad, bad, sign, marked, Nat.not_le_of_lt bad, invalid, spec_ok,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]
  simp [lowBad, low, highBad, bad, sign, marked, Nat.le_of_not_gt low, Nat.le_of_not_gt bad]
  step as ⟨tens, tensVal⟩
  step as ⟨pair, pairVal⟩
  simp [tensVal, pairVal, highVal, lowVal]

def appendPair (value : Nat) (byte : U8) : core.result.Result Nat DataRecordError :=
  let high := byte.val / 16
  let low := byte.val % 16
  if high ≤ 9 ∧ low ≤ 9 then .Ok (value * 100 + high * 10 + low) else .Err invalid

theorem append_exact (value : U64) (byte : U8)
    (fits : value.val * 100 + 99 ≤ U64.max) :
    proof_append_bcd_byte value byte ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok total => .Ok total.val) = appendPair value.val byte ⦄ := by
  unfold proof_append_bcd_byte appendPair
  step as ⟨high, highBits, _⟩
  have highVal : high.val = byte.val / 16 := by
    simpa [Nat.shiftRight_eq_div_pow] using highBits
  have lowVal : (byte &&& 15#u8).val = byte.val % 16 := by
    change byte.val &&& (2^4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [lift, bind_ok]
  have highBad : 9#u8 < high ↔ 9 < byte.val / 16 := by
    change 9 < high.val ↔ _
    rw [highVal]
  have lowBad : 9#u8 < (byte &&& 15#u8) ↔ 9 < byte.val % 16 := by
    change 9 < (byte &&& 15#u8).val ↔ _
    rw [lowVal]
  by_cases h : 9 < byte.val / 16
  · simp [highBad, h, Nat.not_le_of_lt h, invalid, spec_ok,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]
  by_cases l : 9 < byte.val % 16
  · simp [highBad, h, lowBad, l, Nat.not_le_of_lt l, invalid, spec_ok,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]
  simp only [highBad, h, lowBad, l, ite_false, Nat.le_of_not_gt h, Nat.le_of_not_gt l, and_self, ite_true]
  step as ⟨scaled, scaledVal⟩
  step as ⟨tens, tensVal⟩
  step as ⟨pair, pairVal⟩
  step as ⟨total, totalVal⟩
  simp [totalVal, scaledVal, pairVal, tensVal, highVal, lowVal, Nat.add_assoc]

def appendAll (bytes : List U8) (value : Nat) : core.result.Result Nat DataRecordError :=
  match bytes with
  | [] => .Ok value
  | byte :: rest =>
    match appendPair value byte with
    | .Err err => .Err err
    | .Ok total => appendAll rest total

def projectedAppendAll (bytes : List U8) (value : U64) :
    Result (core.result.Result U64 DataRecordError) := do
  match bytes with
  | [] => ok (.Ok value)
  | byte :: rest => do
    let decoded ← proof_append_bcd_byte value byte
    match decoded with
    | .Err err => ok (.Err err)
    | .Ok total => projectedAppendAll rest total

theorem appendPair_bound (byte : U8) (value total : Nat)
    (decoded : appendPair value byte = .Ok total) : total ≤ value * 100 + 99 := by
  dsimp [appendPair] at decoded
  split at decoded
  · rename_i digits
    rcases digits with ⟨high, low⟩
    cases decoded
    omega
  · cases decoded

theorem append_all_exact (bytes : List U8) (value : U64) (digits : Nat)
    (bounded : value.val < 100 ^ digits) (short : digits + bytes.length ≤ 9) :
    projectedAppendAll bytes value ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok total => .Ok total.val) = appendAll bytes value.val ⦄ := by
  induction bytes generalizing value digits with
  | nil => simp [projectedAppendAll, appendAll, spec_ok]
  | cons byte rest ih =>
    have ceiling : 100 ^ (digits + 1) ≤ 100 ^ 9 :=
      Nat.pow_le_pow_right (by decide) (by simp at short; omega)
    rw [pow_succ] at ceiling
    have maxBound : 100 ^ 9 ≤ U64.max := by rw [U64.max_eq]; decide
    have fits : value.val * 100 + 99 ≤ U64.max := by omega
    simp only [projectedAppendAll, appendAll]
    apply spec_bind (append_exact value byte fits)
    intro result exactStep
    cases result with
    | Err err =>
      simp only at exactStep
      rw [← exactStep]
      simp [spec_ok]
    | Ok total =>
      simp only at exactStep
      rw [← exactStep]
      have stepBound := appendPair_bound byte value.val total.val exactStep.symm
      apply ih total (digits + 1)
      · rw [pow_succ]
        omega
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using short

def projectedMagnitude (bytes : List U8) : Result (core.result.Result (U64 × Bool) DataRecordError) := do
  match bytes with
  | [] => ok (.Ok (0#u64, false))
  | byte :: rest => do
    let decoded ← proof_first_bcd_byte byte
    match decoded with
    | .Err err => ok (.Err err)
    | .Ok (value, negative) => do
      let appended ← projectedAppendAll rest value
      match appended with
      | .Err err => ok (.Err err)
      | .Ok total => ok (.Ok (total, negative))

def magnitude (bytes : List U8) : core.result.Result (Nat × Bool) DataRecordError :=
  match bytes with
  | [] => .Ok (0, false)
  | byte :: rest =>
    match firstPair byte with
    | .Err err => .Err err
    | .Ok (value, negative) =>
      match appendAll rest value with
      | .Err err => .Err err
      | .Ok total => .Ok (total, negative)

theorem firstPair_bound (byte : U8) (value : Nat) (sign : Bool)
    (decoded : firstPair byte = .Ok (value, sign)) : value < 100 := by
  dsimp [firstPair] at decoded
  split at decoded
  · split at decoded
    · cases decoded
      omega
    · cases decoded
  · split at decoded
    · rename_i digits
      rcases digits with ⟨high, low⟩
      cases decoded
      omega
    · cases decoded

theorem magnitude_exact (wire : List U8) (lsbOrder : Bool) (short : wire.length ≤ 9) :
    projectedMagnitude (if lsbOrder then wire else wire.reverse) ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok (total, negative) => .Ok (total.val, negative)) =
      magnitude (if lsbOrder then wire else wire.reverse) ⦄ := by
  let ordered := if lsbOrder then wire else wire.reverse
  have fits : ordered.length ≤ 9 := by cases lsbOrder <;> simp_all [ordered]
  change projectedMagnitude ordered ⦃ result => _ = magnitude ordered ⦄
  generalize ordered = bytes at fits ⊢
  cases bytes with
  | nil => simp [projectedMagnitude, magnitude, spec_ok]
  | cons byte rest =>
    simp only [projectedMagnitude, magnitude]
    apply spec_bind (first_exact byte)
    intro result first
    cases result with
    | Err err =>
      simp only at first
      rw [← first]
      simp [spec_ok]
    | Ok pair =>
      rcases pair with ⟨value, negative⟩
      simp only at first
      rw [← first]
      have bound : value.val < 100 ^ 1 := firstPair_bound _ _ _ first.symm
      apply spec_bind (append_all_exact rest value 1 bound (by simpa [Nat.add_comm] using fits))
      intro result appended
      cases result <;> dsimp at appended ⊢ <;> rw [← appended] <;> simp [spec_ok]

#print axioms magnitude_exact
#print axioms append_all_exact
#print axioms first_exact
#print axioms append_exact
end ProductionBcd
