import ProductionDifeScanProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace ProductionRecordScan

def terminal (byte : U8) : Bool := decide (byte.val < 128)

theorem vife_find (split : SplitLaw) (bytes : Slice U8) (remaining : Usize) :
    proof_vife_find bytes remaining ⦃ found =>
      found.map UScalar.val = (bytes.val.take remaining.val).findIdx? terminal ⦄ := by
  generalize value : remaining.val = n
  induction n generalizing bytes remaining with
  | zero =>
    have zero : remaining = 0#usize := UScalar.eq_of_val_eq value
    rw [proof_vife_find.eq_def]
    simp [zero, spec_ok]
  | succ n ih =>
    have nonzero : remaining ≠ 0#usize := by
      intro h
      simp [h] at value
    rw [proof_vife_find.eq_def]
    simp only [nonzero, ite_false, split bytes, bind_ok]
    cases wire : bytes.val with
    | nil => simp [spec_ok]
    | cons byte tail =>
      simp only [List.head?_cons, Option.map_some, lift, bind_ok, mask_clear]
      by_cases low : byte.val < 128
      · simp [low, terminal, List.findIdx?_cons, spec_ok]
      · simp only [low, decide_false, terminal, List.take_succ_cons, List.findIdx?_cons, Bool.false_eq_true, ite_false]
        have one : (1#usize).val = 1 := rfl
        change (if byte.val < 128 then ok (some 0#usize) else (do
          let previous ← remaining - 1#usize
          let found ← proof_vife_find (bytes.drop 1#usize) previous
          match found with
          | none => ok none
          | some index =>
            let following ← index + 1#usize
            ok (some following))) ⦃ _ ⦄
        rw [ite_eq_right low]
        apply spec_bind (Usize.sub_spec (x := remaining) (y := 1#usize) (by omega))
        intro rest reduced
        have exactRemaining : rest.val = n := by omega
        apply spec_bind (ih (bytes.drop 1#usize) rest exactRemaining)
        intro found result
        rw [show (bytes.drop 1#usize).val = tail by simp [wire]] at result
        cases found with
        | none => simp [← result, spec_ok]
        | some index =>
          simp only [Option.map_some] at result
          have bound := (List.findIdx?_eq_some_iff_getElem.mp result.symm).1
          have machine : remaining.val ≤ Usize.max := by scalar_tac
          simp only [List.length_take] at bound
          have fits : index.val + (1#usize).val ≤ Usize.max := by omega
          apply spec_bind (Usize.add_spec fits)
          intro following exact
          simp [spec_ok, ← result]
          omega

#print axioms vife_find

end ProductionRecordScan
