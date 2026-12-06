import ProductionVifeTransformsProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer.value_information
open ProductionVifeTransforms

noncomputable section
namespace ProductionVifeRows

def adjustments (byte : U8) (combinable : Bool) : Int × Int :=
  if combinable then (0, 0)
  else
    let code := byte.val % 128
    (if code = 48 ∨ code = 50 then -3
     else if code = 49 then -9
     else if 112 ≤ code ∧ code ≤ 119 then (byte.val % 8 : Int) - 6
     else if code = 125 then 3 else 0,
     if 120 ≤ code ∧ code ≤ 123 then (byte.val % 4 : Int) - 3 else 0)

private theorem masked127 (byte : U8) : (byte &&& 127#u8).val = byte.val % 128 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 7

private theorem masked7 (byte : U8) : (byte &&& 7#u8).val = byte.val % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 3

private theorem masked3 (byte : U8) : (byte &&& 3#u8).val = byte.val % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 2

private theorem cast_byte (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac)

private theorem byte_literal (n : Nat) : (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := by
  simp [UScalar.val]

local macro "row_finish" : tactic =>
  `(tactic| (
    try simp only [UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv, masked127] at *
    try simp [byte_literal, adjustments] at *
    all_goals first | omega | (split_ifs <;> omega)))

local macro "normalize_row" : tactic =>
  `(tactic|
    (simp only [lift, bind_ok, VifInfo.EMPTY]
     repeat' split
     all_goals
       first
       | row_finish
       | (step
          all_goals
            simp only [cast_byte, masked7, masked3] at *
            first | scalar_tac | row_finish)))

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem rows_exact (byte : U8) (combinable : Bool) :
    orthogonal_vife_info byte combinable ⦃ row =>
      (row.scale.val, row.offset.val) = adjustments byte combinable ⦄ := by
  cases combinable
  case true =>
    simp only [orthogonal_vife_info, Bool.true_eq, ite_true, proof_combinable_row, adjustments,
      lift, bind_ok, VifInfo.EMPTY]
    split <;> simp
  case false =>
    simp only [orthogonal_vife_info, Bool.false_eq_true, ite_false, lift, bind_ok]
    split
    · unfold proof_orthogonal_row_0
      normalize_row
    · split
      · unfold proof_orthogonal_row_1
        normalize_row
      · split
        · unfold proof_orthogonal_row_2
          normalize_row
        · unfold proof_orthogonal_row_3
          normalize_row

theorem rows_bounded (byte : U8) (combinable : Bool) :
    orthogonal_vife_info byte combinable ⦃ row =>
      -9 ≤ row.scale.val ∧ row.scale.val ≤ 3 ∧
      -3 ≤ row.offset.val ∧ row.offset.val ≤ 0 ⦄ := by
  apply spec_mono (rows_exact byte combinable)
  intro row exact
  have scale := congrArg Prod.fst exact
  have offset := congrArg Prod.snd exact
  cases combinable
  · simp only [adjustments, Bool.false_eq_true, ite_false] at scale
    simp only [adjustments, Bool.false_eq_true, ite_false] at offset
    split_ifs at scale offset <;> omega
  · simp [adjustments] at scale offset
    omega

private theorem result_exists {α : Type} {act : Result α} {post : α → Prop}
    (checked : act ⦃ post ⦄) : ∃ value, act = ok value ∧ post value := by
  cases act with
  | ret value => exact ⟨value, rfl, (spec_ok value).mp checked⟩
  | vis effect continuation => simp at checked
  | div => simp at checked

theorem row_law : ∃ row : RowLookup, RowLaw row := by
  have returns : ∀ byte flag, ∃ row, orthogonal_vife_info byte flag = ok row ∧
      jumpFits row.scale.val ∧ jumpFits row.offset.val := by
    intro byte flag
    obtain ⟨row, returned, loS, hiS, loO, hiO⟩ := result_exists (rows_bounded byte flag)
    exact ⟨row, returned, by unfold jumpFits; omega, by unfold jumpFits; omega⟩
  choose row values using returns
  exact ⟨row, values⟩

def foldAdjustments : Nat → Bool → List U8 → Int × Int → Int × Int
  | 0, _, _, current | _, _, [], current => current
  | count + 1, combinable, byte :: tail, (scale, offset) =>
    if byte = 252#u8 then foldAdjustments count true tail (scale, offset)
    else
      let (scaleDelta, offsetDelta) := adjustments byte combinable
      let updated := (scale + scaleDelta, offset + offsetDelta)
      if !combinable && byte.val % 128 = 127 then updated
      else foldAdjustments count false tail updated

private theorem fold_agrees (row : RowLookup) (rows : RowLaw row)
    (fuel : Nat) (flag : Bool) (bytes : List U8) (scale offset : Int) :
    foldSpec row fuel flag bytes (scale, offset) = foldAdjustments fuel flag bytes (scale, offset) := by
  induction fuel generalizing flag bytes scale offset with
  | zero => rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons byte tail =>
      have checked := rows_exact byte flag
      rw [(rows byte flag).1, spec_ok] at checked
      have scaleDelta := congrArg Prod.fst checked
      have offsetDelta := congrArg Prod.snd checked
      have escape : (byte &&& 127#u8) = 127#u8 ↔ byte.val % 128 = 127 := by
        rw [UScalar.eq_equiv, masked127]
        rfl
      simp [foldSpec, foldAdjustments, escape, ← scaleDelta, ← offsetDelta, ih, Bool.and_eq_true]

theorem bounded_fold_exact (splitFirst : SliceSplit) (bytes : Slice U8)
    (limited : bytes.val.length ≤ 10) (scale offset : Isize)
    (scaleBound : jumpFits scale.val) (offsetBound : jumpFits offset.val) :
    proof_vife_fold bytes false (scale, offset) (Slice.len bytes) ⦃ result =>
      (result.1.val, result.2.val) =
        foldAdjustments bytes.val.length false bytes.val (scale.val, offset.val) ⦄ := by
  obtain ⟨rows, rowLaw⟩ := row_law
  apply spec_mono (bounded_fold splitFirst rows rowLaw bytes limited scale offset scaleBound offsetBound)
  intro result exact
  rw [exact, fold_agrees rows rowLaw]

#print axioms bounded_fold_exact

#print axioms rows_exact
#print axioms rows_bounded
#print axioms row_law

end ProductionVifeRows
