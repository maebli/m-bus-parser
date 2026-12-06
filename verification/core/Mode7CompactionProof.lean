import Mode7PlainProof

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7Compaction

def packed (bytes : List U8) (encrypted pad : Nat) : List U8 :=
  let compact := Mode7CompletionBytes.copyLeft bytes 2 0 (encrypted - pad - 2)
  let shifted := Mode7CompletionBytes.copyLeft compact encrypted (encrypted - pad - 2)
    (bytes.length - encrypted)
  shifted.take (bytes.length - pad - 2) ++ List.replicate (pad + 2) 0#u8

private theorem candidate_bound (payload : Mode7Payload) (encrypted : Nat) (bytes : List U8)
    (padding : Usize) (found : Mode7Plain.candidate payload encrypted bytes = some padding) :
    padding.val ≤ encrypted - 2 := by
  rcases bytes with _ | ⟨first, _ | ⟨second, rest⟩⟩ <;> simp [Mode7Plain.candidate] at found
  obtain ⟨_, _, found⟩ := found
  split at found
  · cases found
    simp
  · split at found
    · contradiction
    · split at found
      · contradiction
      · rename_i good
        split at found
        · cases found
          simp [core.convert.num.FromUsizeU8.from_val_eq]
          omega
        · contradiction

set_option linter.unusedSimpArgs false in

theorem exact (payload : Mode7Payload) (dataLength encrypted : Usize) (target : Slice U8)
    (minimum : 2 ≤ encrypted.val) (fits : encrypted.val ≤ target.val.length)
    (length_eq : dataLength.val = target.val.length) :
    payload.proof_finish_plain dataLength encrypted target ⦃ outcome =>
      match Mode7Plain.candidate payload encrypted.val target.val with
      | none => outcome.1 = .Err .DecryptionFailed ∧
          outcome.2.val = List.replicate target.val.length 0#u8
      | some padding =>
        (∃ length, outcome.1 = .Ok length ∧ length.val = target.val.length - padding.val - 2) ∧
          outcome.2.val = packed target.val encrypted.val padding.val ⦄ := by
  unfold Mode7Payload.proof_finish_plain
  apply spec_bind (Mode7Plain.validation_exact payload encrypted target minimum fits)
  intro result same
  subst result
  cases found : Mode7Plain.candidate payload encrypted.val target.val with
  | none =>
    step as ⟨zeroed, _, contents⟩
    simp [found, contents, spec_ok]
  | some padding =>
    have paddingFits := candidate_bound payload encrypted.val target.val padding found
    simp only
    step as ⟨boundary, boundaryVal⟩
    refine spec_bind (Mode7CompletionBytes.copy_exact target 2#usize boundary 0#usize
      (by simp; omega) (by omega) (by simp)) ?_
    intro compact compactVal
    have compactLength : compact.val.length = target.val.length := by simp [compactVal]
    step as ⟨dest, destVal⟩
    refine spec_bind (Mode7CompletionBytes.copy_exact compact encrypted dataLength dest
      (by omega) (by omega) (by omega)) ?_
    intro shifted shiftedVal
    have shiftedLength : shifted.val.length = target.val.length := by simp [shiftedVal, compactLength]
    step as ⟨remaining, remainingVal⟩
    step as ⟨length, lengthVal⟩
    have lengthFits : length.val ≤ shifted.val.length := by omega
    simp [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      lengthFits, UScalar.le_equiv, Slice.length]
    step as ⟨wiped, wipedLength, wipedVal⟩
    have wipedCount : wiped.val.length = padding.val + 2 := by
      simp [Slice.length, Slice.drop, shiftedLength] at wipedLength
      omega
    have tail_eq : (shifted.drop length).val.length = padding.val + 2 := by
      simp [Slice.drop, shiftedLength]
      omega
    have wipedBytes : wiped.val = List.replicate (padding.val + 2) 0#u8 := by
      rw [wipedVal, show (shifted.drop length).length = padding.val + 2 from tail_eq]
    have remainingTail : target.val.length - length.val = padding.val + 2 := by omega
    have lengthExact : length.val = target.val.length - padding.val - 2 := by omega
    have zeroedTail : (shifted.val.setSlice! length.val wiped.val) =
        shifted.val.take length.val ++ List.replicate (padding.val + 2) 0#u8 := by
      simp [List.setSlice!, wipedBytes, shiftedLength, remainingTail,
        List.drop_eq_nil_of_le (show shifted.val.length ≤ length.val + (padding.val + 2) by omega)]
    simp only [zeroedTail]
    simp [spec_ok, found, lengthExact, packed, compactVal, shiftedVal,
      length_eq, boundaryVal, destVal]

theorem packed_bytes (bytes : List U8) (encrypted pad : Nat)
    (minimum : 2 ≤ encrypted) (fits : encrypted ≤ bytes.length) (paddingFits : pad ≤ encrypted - 2) :
    packed bytes encrypted pad =
      (bytes.drop 2).take (encrypted - pad - 2) ++ bytes.drop encrypted ++ List.replicate (pad + 2) 0#u8 := by
  let moved := encrypted - pad - 2
  let ciphertext := (bytes.drop 2).take moved
  let compact := Mode7CompletionBytes.copyLeft bytes 2 0 moved
  have fitsCopy : 2 + moved ≤ bytes.length := by omega
  have first : compact = ciphertext ++ bytes.drop moved := by
    simpa [compact, ciphertext] using Mode7CompletionBytes.copyLeft_splice bytes 2 0 moved fitsCopy (by decide)
  have cipherSize : ciphertext.length = moved := by
    simp [ciphertext, Nat.min_eq_left (show moved ≤ bytes.length - 2 by omega)]
  have compactSize : compact.length = bytes.length := by simp [compact]
  have head : compact.take moved = ciphertext := by rw [first, List.take_left' cipherSize]
  have tail : compact.drop encrypted = bytes.drop encrypted := by
    rw [first, List.drop_append, cipherSize, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1
    omega
  have copyBound : encrypted + (bytes.length - encrypted) ≤ compact.length := by omega
  have after : Mode7CompletionBytes.copyLeft compact encrypted moved (bytes.length - encrypted) =
      ciphertext ++ bytes.drop encrypted ++ compact.drop (moved + (bytes.length - encrypted)) := by
    rw [Mode7CompletionBytes.copyLeft_splice _ _ _ _ copyBound (by omega), head, tail]
    simp
  have prefixSize : (ciphertext ++ bytes.drop encrypted).length = bytes.length - pad - 2 := by
    simp [cipherSize, moved]
    omega
  unfold packed
  change (Mode7CompletionBytes.copyLeft compact encrypted moved (bytes.length - encrypted)).take _ ++ _ = _
  rw [after, List.take_left' prefixSize]

#print axioms packed_bytes
#print axioms exact

end Mode7Compaction
