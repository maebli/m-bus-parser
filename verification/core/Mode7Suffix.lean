import ProductionMode7

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode7

namespace Mode7Suffix

set_option linter.unusedSimpArgs false in
theorem equal_bytes (left right : Slice U8) :
    proof_same_bytes left right = ok (decide (left.val = right.val)) := by
  rw [proof_same_bytes.eq_def]
  rcases lhs : left.val with _ | ⟨head, rest⟩ <;>
    rcases rhs : right.val with _ | ⟨first, tail⟩ <;>
    simp [core.slice.Slice.is_empty, Slice.length, Slice.len, lhs, rhs, Slice.index_usize,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  by_cases same : head = first
  · have smaller : (left.drop 1#usize).val.length < left.val.length := by simp [lhs]
    simpa [same, lhs, rhs] using equal_bytes (left.drop 1#usize) (right.drop 1#usize)
  · simp [same]
termination_by left.val.length

set_option linter.unusedSimpArgs false in
theorem suffix_exact (transport data : Slice U8) :
    proof_suffix transport data =
      ok (decide (data.val.length ≤ transport.val.length ∧
        transport.val.drop (transport.val.length - data.val.length) = data.val)) := by
  unfold proof_suffix
  by_cases fits : data.val.length ≤ transport.val.length
  · have bound : data.len ≤ transport.len := by simpa using fits
    simp only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt_of_ge fits, ↓reduceIte]
    have subtracted : (transport.len - data.len) ⦃ offset =>
        offset.val = transport.val.length - data.val.length ⦄ := by step; assumption
    cases diff : (transport.len - data.len) using Result.cases
    · rename_i offset
      rw [diff, spec_ok] at subtracted
      have offsetFits : offset.val ≤ transport.val.length := by omega
      simp [diff, subtracted, offsetFits, UScalar.le_equiv, Slice.length,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, equal_bytes, fits]
    · simp [diff] at subtracted
    · simp [diff] at subtracted
  · simp [UScalar.lt_equiv, Nat.lt_of_not_ge fits, fits]

#print axioms equal_bytes
#print axioms suffix_exact

end Mode7Suffix
