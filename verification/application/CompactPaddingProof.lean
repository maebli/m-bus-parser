import ProductionExpand

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionExpand

theorem padding_correct (remaining : Slice U8) :
    compact.has_trailing_data remaining ⦃ invalid =>
      invalid = remaining.val.any (fun byte => byte != 0x2F#u8) ⦄ := by
  rw [compact.has_trailing_data.eq_def]
  cases contents : remaining.val with
  | nil => simp [core.slice.Slice.is_empty, contents, spec_ok]
  | cons byte tail =>
    simp only [core.slice.Slice.is_empty, Slice.length, contents, List.length_cons,
      Nat.succ_ne_zero, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    step
    have first : i = byte := by
      have index : remaining.val[0]? = some i := by
        rw [List.getElem?_eq_getElem (by simp [contents])]
        exact congrArg some i_post.symm
      simpa [contents] using index.symm
    by_cases different : byte ≠ 0x2F#u8
    · simp [first, different, spec_ok]
    · have same : byte = 0x2F#u8 := not_ne_iff.mp different
      simp only [first, same, beq_self_eq_true, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step
      have suffix : s.val = tail := by simpa [contents, Slice.drop] using s_post
      have less : s.val.length < remaining.val.length := by simp [suffix, contents]
      simpa [contents, suffix, same, bne] using padding_correct s
termination_by remaining.val.length
decreasing_by exact less

end ProductionExpand
