import FormatA

open Aeneas Aeneas.Std Result WP
open wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace MeterIdentification

def decimalValue (accumulator : Nat) : List U8 → Except Nat Nat
  | [] => .ok accumulator
  | byte :: rest =>
    let tens := byte.val / 16
    let units := byte.val % 16
    if tens ≤ 9 ∧ units ≤ 9 then decimalValue (100 * accumulator + 10 * tens + units) rest
    else .error accumulator

def hasValue (digits : Aeneas.Std.Array U8 4#usize) (expected : Except Nat Nat) :
    core.result.Result U32 ApplicationLayerError → Prop
  | .Ok number => expected = .ok number.val
  | .Err (.IdentificationNumberError original accumulator) =>
    original = digits ∧ expected = .error accumulator.val
  | .Err _ => False

private theorem loop_correct (digits : Aeneas.Std.Array U8 4#usize) (remaining : List U8)
    (slice : Slice U8) (bytes : slice.val = remaining.reverse) (number : U32)
    (length : remaining.length ≤ 4) (bound : number.val < 100 ^ (4 - remaining.length)) :
    bcd_hex_digits_to_u32_loop ⟨⟨slice, 0⟩⟩ digits number
      ⦃ hasValue digits (decimalValue number.val remaining) ⦄ := by
  induction remaining generalizing slice number with
  | nil =>
    unfold bcd_hex_digits_to_u32_loop
    rw [loop.eq_1]
    simp [bcd_hex_digits_to_u32_loop.body, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back, bytes, spec_ok, hasValue, decimalValue]
  | cons byte rest ih =>
    unfold bcd_hex_digits_to_u32_loop
    rw [loop.eq_1]
    simp [bcd_hex_digits_to_u32_loop.body, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back, bytes, lift]
    have unitsEq : byte.val &&& 15 = byte.val % 16 := by
      exact Nat.and_two_pow_sub_one_eq_mod byte.val 4
    step
    have tensEq : x.val = byte.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using x_post
    by_cases units : byte.val % 16 ≤ 9
    · by_cases tens : byte.val / 16 ≤ 9
      · simp [unitsEq, tensEq, Nat.not_lt_of_ge units, Nat.not_lt_of_ge tens, decimalValue, units, tens]
        have places : 4 - (byte :: rest).length ≤ 3 := by simp
        have numberBound : number.val < 1000000 := lt_of_lt_of_le bound
          (Nat.pow_le_pow_right (by decide) places)
        step
        step
        step
        step
        have nextValue : x.val = 100 * number.val + 10 * (byte.val / 16) + byte.val % 16 := by
          simp_all [core.convert.num.FromU32U8.from_val_eq]
          omega
        have nextBound : x.val < 100 ^ (4 - rest.length) := by
          have exp : 4 - rest.length = (4 - (byte :: rest).length) + 1 := by simp at length ⊢; omega
          rw [exp, Nat.pow_succ, nextValue]
          omega
        rw [← nextValue]
        have result := ih (Slice.from rest.reverse (by scalar_tac)) (by simp) x (by simp at length; omega) nextBound
        simpa [bcd_hex_digits_to_u32_loop, bcd_hex_digits_to_u32_loop.body,
          core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
          core.slice.iter.IteratorSliceIter.next_back, lift] using result
      · simp [unitsEq, tensEq, Nat.not_lt_of_ge units, Nat.lt_of_not_ge tens,
          decimalValue, tens, spec_ok, hasValue]
    · simp [unitsEq, Nat.lt_of_not_ge units, decimalValue, units, spec_ok, hasValue]

theorem identification_correct (digits : Aeneas.Std.Array U8 4#usize) :
    bcd_hex_digits_to_u32 digits ⦃ hasValue digits (decimalValue 0 digits.val.reverse) ⦄ := by
  unfold bcd_hex_digits_to_u32
  simp [lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  apply loop_correct
  all_goals simp

#print axioms identification_correct

end MeterIdentification
