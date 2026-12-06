import ProductionMode7

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption

namespace AesCbcWorker

abbrev OpenBlocks := Slice U8 → Slice U8 → Slice U8 →
  Result (core.result.Result Unit DecryptionError × Slice U8)

def completeWidth (length : Nat) : Nat := length / 16 * 16

theorem complete_le (length : Nat) : completeWidth length ≤ length :=
  Nat.div_mul_le_self length 16

private theorem block_length (length : Usize) :
    ∃ quotient width : Usize,
      length / 16#usize = ok quotient ∧ quotient * 16#usize = ok width ∧
      width.val = completeWidth length.val := by
  have quotient_spec := Usize.div_spec length (y := 16#usize) (by decide)
  cases q_eq : length / 16#usize using Result.cases <;> simp [q_eq, spec_ok] at quotient_spec
  rename_i quotient
  have short : quotient.val * (16#usize).val ≤ Usize.max := by
    rw [quotient_spec]
    exact le_trans (complete_le length.val) (by scalar_tac)
  have width_spec := Usize.mul_spec (x := quotient) (y := 16#usize) short
  cases w_eq : quotient * 16#usize using Result.cases <;> simp [w_eq, spec_ok] at width_spec
  rename_i width
  exact ⟨quotient, width, rfl, w_eq, by simpa [completeWidth, quotient_spec] using width_spec⟩

def take (data : Slice U8) (count : Nat) : Slice U8 :=
  Slice.from (data.val.take count) (by simp)

private def write (target source : Slice U8) : Slice U8 :=
  Slice.from (target.val.setSlice! 0 source.val) (by simp)

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8
abbrev Worker := Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Outcome

def expected (openBlocks : OpenBlocks) : Worker :=
  fun data key iv output => do
    if key.val.length ≠ 16 then ok (.Err .InvalidKeyLength, output)
    else if iv.val.length ≠ 16 ∨ data.val = [] ∨ output.val.length < data.val.length then
      ok (.Err .InvalidDataLength, output)
    else
      let width := completeWidth data.val.length
      if width = 0 then ok (.Ok data.len, write output data)
      else
        let (opened, changed) ← openBlocks key iv (take data width)
        ok ((match opened with | .Ok _ => .Ok data.len | .Err error => .Err error),
          write output (write data changed))

set_option linter.unusedSimpArgs false in
theorem exact (openBlocks : OpenBlocks)
    (primitive : proof_aes_cbc_blocks = openBlocks) :
    decrypt_aes_cbc_into = expected openBlocks := by
  funext data key iv output
  unfold decrypt_aes_cbc_into expected
  rw [primitive]
  by_cases keyWidth : key.val.length = 16 <;> simp [keyWidth]
  by_cases ivWidth : iv.val.length = 16 <;> simp [ivWidth]
  by_cases nonempty : data.val = [] <;>
    simp [nonempty, core.slice.Slice.is_empty, Slice.len]
  by_cases capacity : data.val.length ≤ output.val.length
  · simp [capacity, Nat.not_lt_of_ge capacity, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, core.slice.Slice.copy_from_slice,
      List.slice, Slice.len, Nat.min_eq_left capacity]
    obtain ⟨quotient, width, div_eq, mul_eq, width_eq⟩ := block_length data.len
    simp only [Slice.len_val] at width_eq
    simp only [Slice.len] at div_eq
    simp only [div_eq, mul_eq, bind_ok, width_eq]
    have fits : completeWidth data.val.length ≤ data.val.length := complete_le _
    by_cases zero : completeWidth data.val.length = 0
    · simp [zero, write]
    · simp [zero, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        List.slice, width_eq, fits, take, write]
      congr 1
      funext result
      obtain ⟨opened, changed⟩ := result
      cases opened <;> simp
  · simp [capacity, Nat.lt_of_not_ge capacity, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]


theorem partial_bytes (data key iv output : Slice U8)
    (keyWidth : key.val.length = 16) (ivWidth : iv.val.length = 16)
    (nonempty : data.val ≠ []) (capacity : data.val.length ≤ output.val.length)
    (short : data.val.length < 16) :
    decrypt_aes_cbc_into data key iv output ⦃ outcome =>
      outcome.1 = .Ok data.len ∧
      outcome.2.val = data.val ++ output.val.drop data.val.length ⦄ := by
  rw [exact _ rfl]
  have zero : completeWidth data.val.length = 0 := by
    simp [completeWidth, Nat.div_eq_of_lt short]
  simp [expected, keyWidth, ivWidth, nonempty, Nat.not_lt_of_ge capacity,
    zero, write, List.setSlice!, Nat.min_eq_left capacity, spec_ok]

theorem opened_bytes (data key iv output changed : Slice U8)
    (opened : core.result.Result Unit DecryptionError)
    (keyWidth : key.val.length = 16) (ivWidth : iv.val.length = 16)
    (nonempty : data.val ≠ []) (capacity : data.val.length ≤ output.val.length)
    (full : completeWidth data.val.length ≠ 0)
    (cipher : proof_aes_cbc_blocks key iv (take data (completeWidth data.val.length)) =
      ok (opened, changed))
    (changedWidth : changed.val.length = completeWidth data.val.length) :
    decrypt_aes_cbc_into data key iv output ⦃ outcome =>
      outcome.1 = (match opened with | .Ok _ => .Ok data.len | .Err error => .Err error) ∧
      outcome.2.val = changed.val ++ data.val.drop (completeWidth data.val.length) ++
        output.val.drop data.val.length ⦄ := by
  rw [exact _ rfl]
  have fits := complete_le data.val.length
  have sourceWidth : (changed.val ++ data.val.drop (completeWidth data.val.length)).length =
      data.val.length := by
    simp [changedWidth]
    omega
  have changedAll : changed.val.take (completeWidth data.val.length) = changed.val := by
    rw [← changedWidth, List.take_length]
  have dataAll : (changed.val ++ data.val.drop (completeWidth data.val.length)).take
      data.val.length = changed.val ++ data.val.drop (completeWidth data.val.length) := by
    exact List.take_of_length_le (le_of_eq sourceWidth)
  simp [expected, keyWidth, ivWidth, nonempty, Nat.not_lt_of_ge capacity, full, cipher, bind_ok, spec_ok]
  simp only [write, Slice.from_val, List.setSlice!, List.take_zero, List.nil_append,
    Nat.zero_add, Nat.sub_zero, changedWidth, Nat.min_eq_left fits, changedAll,
    sourceWidth, Nat.min_eq_left capacity, dataAll]
  cases opened <;> simp [List.append_assoc]


#print axioms exact
#print axioms partial_bytes
#print axioms opened_bytes

end AesCbcWorker
