import BcdDecode

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace BcdMagnitude

def digitPair (byte : U8) (first : Bool) : Option (Nat × Bool) :=
  let low := byte.val % 16
  let high := byte.val / 16
  let negative := first && decide (high = 15)
  if low > 9 || (high > 9 && !negative) then none
  else some (if negative then low else high * 10 + low, negative)

theorem digitPair_correct (byte : U8) (first : Bool) :
    bcd_digit_pair byte first
      ⦃ decoded => decoded.map (fun (pair, signed) => (pair.val, signed)) = digitPair byte first ⦄ := by
  unfold bcd_digit_pair
  step as ⟨high, highBits, _⟩
  have highVal : high.val = byte.val / 16 := by
    simpa [Nat.shiftRight_eq_div_pow] using highBits
  let low := byte &&& 15#u8
  have lowVal : low.val = byte.val % 16 := by
    change byte.val &&& (2^4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have signEq : high = 15#u8 ↔ byte.val / 16 = 15 := by
    rw [← highVal]
    constructor
    · intro same
      simp [same]
    · intro same
      exact UScalar.eq_of_val_eq (by simpa using same)
  simp only [lift, bind_ok]
  have lowBad : 9#u8 < byte &&& 15#u8 ↔ 9 < byte.val % 16 := by
    change 9 < low.val ↔ _
    rw [lowVal]
  have highBad : 9#u8 < high ↔ 9 < byte.val / 16 := by
    change 9 < high.val ↔ _
    rw [highVal]
  by_cases invalidLow : 9 < byte.val % 16
  · cases first <;> simp [digitPair, lowBad, invalidLow, spec_ok]
  by_cases mark : byte.val / 16 = 15
  · have invalidHigh : 9 < byte.val / 16 := by omega
    have lowBits : (byte &&& 15#u8).val = byte.val % 16 := lowVal
    cases first <;> simp [digitPair, signEq, lowBad, highBad, mark, invalidLow, spec_ok, lowBits]
  by_cases invalidHigh : 9 < byte.val / 16
  · cases first <;> simp [digitPair, signEq, lowBad, highBad, mark, invalidLow, invalidHigh, spec_ok]
  cases first <;> simp [digitPair, signEq, lowBad, highBad, mark, invalidLow, invalidHigh]
  all_goals
    step as ⟨tens, tensVal⟩
    step as ⟨pair, pairVal⟩
    have lowValue : (byte &&& 15#u8).val = byte.val % 16 := lowVal
    simp [tensVal, pairVal, highVal, lowValue]

def orderedIndex (length : Nat) (lsbOrder : Bool) (position : Nat) : Nat :=
  if lsbOrder then position else length - 1 - position

def decodeFrom (bytes : List U8) (lsbOrder : Bool) :
    Nat → Nat → Nat → Bool → Option (Nat × Bool)
  | 0, _, value, negative => some (value, negative)
  | count + 1, position, value, negative =>
    let byte := bytes[orderedIndex bytes.length lsbOrder position]?.getD 0#u8
    match digitPair byte (decide (position = 0)) with
    | none => none
    | some (pair, signed) =>
      decodeFrom bytes lsbOrder count (position + 1) (value * 100 + pair) (negative || signed)

def scan : List U8 → Bool → Nat → Bool → Option (Nat × Bool)
  | [], _, value, negative => some (value, negative)
  | byte :: rest, first, value, negative =>
    match digitPair byte first with
    | none => none
    | some (pair, signed) => scan rest false (value * 100 + pair) (negative || signed)

theorem decode_scan (bytes : List U8) (forward : Bool) (count position value : Nat)
    (negative : Bool) (fits : position + count = bytes.length) :
    decodeFrom bytes forward count position value negative =
      scan ((if forward then bytes else bytes.reverse).drop position) (decide (position = 0)) value negative := by
  let ordered := if forward then bytes else bytes.reverse
  have length : ordered.length = bytes.length := by cases forward <;> simp [ordered]
  change _ = scan (ordered.drop position) _ _ _
  induction count generalizing position value negative with
  | zero =>
    simp only [Nat.add_zero] at fits
    simp [decodeFrom, scan, ← length, fits]
  | succ count ih =>
    have inside : position < ordered.length := by omega
    have getByte : bytes[orderedIndex bytes.length forward position]?.getD 0#u8 = ordered[position] := by
      cases forward with
      | true =>
        have bound : position < bytes.length := by omega
        simp [orderedIndex, ordered, List.getElem?_eq_getElem bound]
      | false =>
        have bound : bytes.length - 1 - position < bytes.length := by omega
        simp [orderedIndex, ordered, List.getElem?_eq_getElem bound, List.getElem_reverse]
    rw [decodeFrom, getByte, List.drop_eq_getElem_cons inside, scan]
    cases decoded : digitPair ordered[position] (decide (position = 0)) with
    | none => rfl
    | some pair =>
      obtain ⟨pair, signed⟩ := pair
      simpa using ih (position + 1) (value * 100 + pair) (negative || signed) (by omega)

private theorem pair_lt (byte : U8) (first negative : Bool) (pair : Nat)
    (accepted : digitPair byte first = some (pair, negative)) : pair < 100 := by
  by_cases low : 9 < byte.val % 16 <;> by_cases high : 9 < byte.val / 16 <;>
    cases signed : (first && decide (byte.val / 16 = 15)) <;>
    simp [digitPair, low, high, signed] at accepted <;> omega

private theorem index_correct (bytes : Slice U8) (lsbOrder : Bool) (position : Usize)
    (inside : position.val < bytes.val.length) :
    (if lsbOrder then ok position else do
      let last ← bytes.len - 1#usize
      last - position)
      ⦃ index => index.val = orderedIndex bytes.val.length lsbOrder position.val ⦄ := by
  cases lsbOrder
  · simp only [Bool.false_eq_true, ite_false, orderedIndex]
    have lengthValue : bytes.len.val = bytes.val.length := by simp [Slice.len]
    step as ⟨last, lastValue⟩
    step as ⟨index, indexValue⟩
    omega
  · simp [orderedIndex, spec_ok]

set_option maxHeartbeats 3000000 in
private theorem loop_correct (bytes : Slice U8) (lsbOrder : Bool) (count : Nat)
    (position : Usize) (value : U64) (negative : Bool)
    (lengthEq : position.val + count = bytes.val.length)
    (short : bytes.val.length ≤ 9) (valueBound : value.val < 100 ^ position.val) :
    bcd_integer_magnitude_loop bytes lsbOrder value negative position
      ⦃ fun (total, signed, valid) =>
        decodeFrom bytes.val lsbOrder count position.val value.val negative =
          if valid then some (total.val, signed) else none ⦄ := by
  induction count generalizing position value negative with
  | zero =>
    have exhausted : ¬ position.val < bytes.val.length := by omega
    unfold bcd_integer_magnitude_loop
    rw [loop.eq_1]
    simp [bcd_integer_magnitude_loop.body, Slice.len, exhausted, decodeFrom, spec_ok]
  | succ count ih =>
    have inside : position.val < bytes.val.length := by omega
    have body :
        bcd_integer_magnitude_loop.body bytes lsbOrder value negative position
          ⦃ out => match out with
            | .done (total, signed, valid) =>
              decodeFrom bytes.val lsbOrder (count + 1) position.val value.val negative =
                if valid then some (total.val, signed) else none
            | .cont (nextValue, nextNegative, nextPosition) =>
              nextPosition.val = position.val + 1 ∧
              nextValue.val < 100 ^ nextPosition.val ∧
              decodeFrom bytes.val lsbOrder (count + 1) position.val value.val negative =
                decodeFrom bytes.val lsbOrder count nextPosition.val nextValue.val nextNegative ⦄ := by
      unfold bcd_integer_magnitude_loop.body
      simp [Slice.len, inside]
      apply spec_bind (index_correct bytes lsbOrder position inside)
      intro index indexValue
      have fitsIndex : index.val < bytes.val.length := by
        cases lsbOrder <;> simp [orderedIndex] at indexValue <;> omega
      simp [Slice.index_usize, fitsIndex]
      let byte : U8 := bytes[index.val]
      apply spec_bind (digitPair_correct byte (decide (position = 0#usize)))
      intro outcome found
      have first : (position = 0#usize) ↔ position.val = 0 := by
        constructor
        · intro h
          simp [h]
        · intro h
          exact UScalar.eq_of_val_eq (by simpa using h)
      have byteExact : bytes.val[orderedIndex bytes.val.length lsbOrder position.val]?.getD 0#u8 = byte := by
        rw [← indexValue]
        simp [byte, fitsIndex]
      simp only [first] at found
      cases outcome with
      | none =>
        have rejected : digitPair byte (decide (position.val = 0)) = none := found.symm
        simp [decodeFrom, byteExact, rejected, spec_ok]
      | some decoded =>
        obtain ⟨pair, signed⟩ := decoded
        have accepted : digitPair byte (decide (position.val = 0)) = some (pair.val, signed) := found.symm
        have pairBound := pair_lt _ _ _ _ accepted
        have powBound : 100 ^ (position.val + 1) ≤ 100 ^ 9 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have nextFits : value.val * 100 + pair.val < 100 ^ (position.val + 1) := by
          rw [Nat.pow_succ]
          omega
        have maxValue : 100 ^ 9 ≤ U64.max := by scalar_tac
        simp only [lift, bind_ok]
        step as ⟨shifted, shiftedVal⟩
        step as ⟨nextValue, nextValueVal⟩
        step as ⟨nextPosition, nextPositionVal⟩
        have exactNextValue : nextValue.val = value.val * 100 + pair.val := by
          simpa [shiftedVal, core.convert.num.FromU64U8.from_val_eq] using nextValueVal
        simp [decodeFrom, byteExact, accepted, exactNextValue, nextPositionVal, nextFits]
    unfold bcd_integer_magnitude_loop
    rw [loop.eq_1]
    apply spec_bind body
    intro out checked
    cases out with
    | done output =>
      obtain ⟨total, signed, valid⟩ := output
      exact (spec_ok _).2 checked
    | cont state =>
      obtain ⟨nextValue, nextNegative, nextPosition⟩ := state
      obtain ⟨nextPositionVal, bound, same⟩ := checked
      change bcd_integer_magnitude_loop bytes lsbOrder nextValue nextNegative nextPosition ⦃ _ ⦄
      rw [same]
      exact ih nextPosition nextValue nextNegative (by omega) bound

def agrees (expected : Option (Nat × Bool)) :
    core.result.Result (U64 × Bool) DataRecordError → Prop
  | .Ok (value, negative) => expected = some (value.val, negative)
  | .Err error => expected = none ∧ error = .DataInformationError .InvalidValueInformation

theorem magnitude_correct (bytes : Slice U8) (lsbOrder : Bool) (short : bytes.val.length ≤ 9) :
    bcd_integer_magnitude bytes lsbOrder
      ⦃ agrees (decodeFrom bytes.val lsbOrder bytes.val.length 0 0 false) ⦄ := by
  unfold bcd_integer_magnitude
  apply spec_bind (loop_correct bytes lsbOrder bytes.val.length 0#usize 0#u64 false
    (by simp) short (by decide))
  rintro ⟨total, negative, valid⟩ checked
  cases valid <;> simp [agrees, spec_ok, core.convert.IntoFrom.into,
    DataRecordError.Insts.CoreConvertFromDataInformationError.from] at checked ⊢ <;> exact checked

#print axioms magnitude_correct

def fastAgrees (input : List U8) (lsbOrder : Bool) (byteCount : Nat)
    (sign : Int) (number : U64 → I32 → F64) : core.result.Result Data DataRecordError → Prop :=
  fun decoded =>
    if byteCount ≤ input.length then
      let segment := input.take byteCount
      let expected := decodeFrom segment lsbOrder byteCount 0 0 false
      match decoded with
      | .Err error => expected = none ∧ error = .DataInformationError .InvalidValueInformation
      | .Ok value =>
        ∃ magnitude : U64, ∃ negative : Bool, ∃ effectiveSign : I32,
          expected = some (magnitude.val, negative) ∧
          effectiveSign.val = (if negative then -sign else sign) ∧
          value.size.val = byteCount ∧ value.value = some (.Number (number magnitude effectiveSign))
    else decoded = .Err .InsufficientData

set_option maxHeartbeats 3000000 in
theorem fast_correct (data : Slice U8) (digits : Usize) (sign : I32) (lsbOrder : Bool)
    (short : digits.val ≤ 15) (even : digits.val % 2 = 0) (safeSign : sign ≠ IScalar.min .I32)
    (number : U64 → I32 → F64)
    (convert : ∀ value effectiveSign, bcd_number_to_float value effectiveSign = ok (number value effectiveSign)) :
    bcd_to_value_internal data digits sign lsbOrder
      ⦃ fastAgrees data.val lsbOrder (digits.val / 2) sign.val number ⦄ := by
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
    apply spec_bind (magnitude_correct segment lsbOrder (by omega))
    intro result validated
    rw [prefixSize, prefixBytes] at validated
    cases result with
    | Err error =>
      simpa [agrees, fastAgrees, fits,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok] using validated
    | Ok pair =>
      obtain ⟨magnitude, negative⟩ := pair
      have correctMagnitude :
          decodeFrom (data.val.take (digits.val / 2)) lsbOrder (digits.val / 2) 0 0 false =
            some (magnitude.val, negative) := validated
      have signSpec : (if negative then -. sign else ok sign)
          ⦃ effectiveSign => effectiveSign.val = (if negative then -sign.val else sign.val) ⦄ := by
        cases negative
        · simp [spec_ok]
        · change IScalar.neg sign ⦃ effectiveSign => effectiveSign.val = -sign.val ⦄
          exact IScalar.neg_step sign safeSign
      simp only [bind_ok]
      apply spec_bind signSpec
      intro effectiveSign exactSign
      simp only [convert, bind_ok]
      apply spec_bind (UScalar.div_ceil.spec digits 2#usize (by decide))
      intro size sizeVal
      have exactSize : size.val = digits.val / 2 := by
        rw [sizeVal, Nat.ceilDiv_eq_add_pred_div]
        change (digits.val + 2 - 1) / 2 = _
        omega
      apply (spec_ok _).2
      unfold fastAgrees
      rw [ite_eq_left fits]
      exact ⟨magnitude, negative, effectiveSign, correctMagnitude, exactSign, exactSize, rfl⟩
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

#print axioms fast_correct
#print axioms floating_route

end BcdMagnitude
