import Mode7CompletionBytesProof

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7Plain

def candidate (payload : Mode7Payload) (encrypted : Nat) (bytes : List U8) : Option Usize :=
  match bytes with
  | first :: second :: _ =>
    if first ≠ 47#u8 ∨ second ≠ 47#u8 then none
    else if payload.configuration.raw.val &&& 8 = 0 then some 0#usize
    else
      match bytes[encrypted - 1]? with
      | none => none
      | some last =>
        if last.val < 1 ∨ last.val > 16 ∨ last.val > encrypted - 2 then none
        else if ((bytes.take encrypted).drop (encrypted - last.val)).all (· == last) then
          some (core.convert.num.FromUsizeU8.from last)
        else none
  | _ => none

set_option linter.unusedSimpArgs false in
theorem validation_exact (payload : Mode7Payload) (encrypted : Usize) (target : Slice U8)
    (minimum : 2 ≤ encrypted.val) (fits : encrypted.val ≤ target.val.length) :
    payload.proof_validate_plain encrypted target ⦃ result =>
      result = candidate payload encrypted.val target.val ⦄ := by
  unfold Mode7Payload.proof_validate_plain candidate
  rcases wire : target.val with _ | ⟨first, _ | ⟨second, rest⟩⟩
  all_goals
    simp [wire, Slice.len, Slice.index_usize, ConfigurationField.impl.raw, lift]
  by_cases firstMarker : first.val = 47 <;> simp [firstMarker]
  by_cases secondMarker : second.val = 47 <;> simp [secondMarker]
  by_cases padding : payload.configuration.raw.val &&& 8 = 0 <;> simp [padding]
  step as ⟨lastIndex, atLast⟩
  have lastFits : lastIndex.val < target.val.length := by omega
  have lastByte : (first :: second :: rest)[encrypted.val - 1]? =
      some (target.val[lastIndex.val]'lastFits) := by
    rw [← wire, ← atLast, List.getElem?_eq_getElem lastFits]
  rw [lastByte]
  let last := target.val[lastIndex.val]'lastFits
  have lastLeft : (first :: second :: rest)[lastIndex.val]? = some last := by
    rw [← wire, List.getElem?_eq_getElem lastFits]
  simp only [lastLeft, bind_ok]
  by_cases nonzero : last.val = 0 <;> simp [nonzero, last]
  by_cases withinNibble : 16 < last.val <;> simp [withinNibble, last]
  step as ⟨maximum, maxValue⟩
  by_cases withinRange : encrypted.val - 2 < last.val
  · simp [withinRange, last, maxValue, spec_ok]
  · simp [withinRange, last, maxValue]
    step as ⟨start, startValue⟩
    have starts : start.val ≤ encrypted.val := by omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.index, starts, fits, lift,
      Mode7CompletionBytes.padding_exact, core.convert.num.FromUsizeU8.from_val_eq, startValue,
      Slice.length, List.slice, wire]
    have cast : UScalar.cast .U8 (core.convert.num.FromUsizeU8.from last) = last := by
      apply UScalar.eq_of_val_eq
      simp [UScalar.cast_val_eq, core.convert.num.FromUsizeU8.from_val_eq]
    simp [List.drop_take, cast]
    split <;> simp_all [spec_ok]
    split <;> simp_all [spec_ok]

#print axioms validation_exact

end Mode7Plain
