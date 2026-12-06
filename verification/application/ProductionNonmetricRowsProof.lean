import ProductionVifeTransformsProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer.value_information

noncomputable section
namespace ProductionNonmetricRows

abbrev Units := List (UnitName × Int)
abbrev Adjusted := Option (Units × Int)

def view (result : Option (Slice m_bus_application_layer.value_information.Unit × Isize)) : Adjusted :=
  result.map fun (units, delta) =>
    (units.val.map fun unit => (unit.name, unit.exponent.val), delta.val)

def primary (code : Nat) : Adjusted :=
  if code ≤ 7 then some ([(.BritishThermalUnit, 1)], 3)
  else if 16 ≤ code ∧ code ≤ 23 then some ([(.AmericanGallon, 1)], 3)
  else if 40 ≤ code ∧ code ≤ 47 then some ([(.BritishThermalUnit, 1), (.Second, -1)], -3)
  else if 64 ≤ code ∧ code ≤ 71 then some ([(.AmericanGallon, 1), (.Minute, -1)], 3)
  else if 88 ≤ code ∧ code ≤ 103 then some ([(.Fahrenheit, 1)], 0)
  else none

def alternate (byte : U8) : Adjusted :=
  if 116 ≤ byte.val % 128 ∧ byte.val % 128 ≤ 119 then some ([(.Fahrenheit, 1)], 0)
  else none

def candidates (coding : ValueInformationCoding) (byte : U8) (first : Option U8) : Adjusted :=
  match coding with
  | .Primary => primary (byte.val % 128)
  | .AlternateVIFExtension => first.bind alternate
  | _ => none

def OptionBranchLaw : Prop :=
  (∀ value : Option U8, m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
    ok (match value with | some x => .Continue x | none => .Break none)) ∧
  m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (Slice m_bus_application_layer.value_information.Unit × Isize) none = ok none

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem candidates_exact (branch : OptionBranchLaw) (coding : ValueInformationCoding)
    (byte : U8) (first : Option U8) :
    proof_nonmetric_candidates coding byte first ⦃ result => view result = candidates coding byte first ⦄ := by
  have mask (value : U8) : (value &&& 127#u8).val = value.val % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod value.val 7
  cases coding with
  | Primary =>
    simp only [proof_nonmetric_candidates, lift, bind_ok, candidates, primary]
    simp only [UScalar.le_equiv, mask, (show (0#u8).val = 0 from rfl), (show (7#u8).val = 7 from rfl), (show (16#u8).val = 16 from rfl), (show (23#u8).val = 23 from rfl), (show (40#u8).val = 40 from rfl), (show (47#u8).val = 47 from rfl), (show (64#u8).val = 64 from rfl), (show (71#u8).val = 71 from rfl), (show (88#u8).val = 88 from rfl), (show (103#u8).val = 103 from rfl), (show (116#u8).val = 116 from rfl), (show (119#u8).val = 119 from rfl), Nat.zero_le, ite_true]
    split_ifs <;> first
      | omega
      | solve | simp [view, spec_ok, Array.val_to_slice, Array.make]
  | AlternateVIFExtension =>
    cases first with
    | none => simp [proof_nonmetric_candidates, branch.1 none, branch.2, candidates, view, spec_ok]
    | some first =>
      unfold proof_nonmetric_candidates
      rw [branch.1 (some first), bind_ok]
      simp only [lift, bind_ok, candidates, Option.bind_some, alternate]
      simp only [UScalar.le_equiv, mask, (show (116#u8).val = 116 from rfl),
        (show (119#u8).val = 119 from rfl)]
      split_ifs <;> first
        | omega
        | solve | simp [view, spec_ok, Array.val_to_slice, Array.make]
  | _ =>
    simp [proof_nonmetric_candidates, candidates, view, spec_ok]

theorem selected_units (branch : OptionBranchLaw) (splitFirst : ProductionVifeTransforms.SliceSplit)
    (coding : ValueInformationCoding) (byte : U8) (first : Option U8)
    (chain : ValueInformationFieldExtensions) :
    non_metric_units coding byte first chain ⦃ result =>
      view result =
        if ProductionVifeTransforms.marker chain.val.length false chain.val then
          candidates coding byte first else none ⦄ := by
  have returned : ∃ result, proof_nonmetric_candidates coding byte first = ok result ∧
      view result = candidates coding byte first := by
    have checked := candidates_exact branch coding byte first
    cases result : proof_nonmetric_candidates coding byte first with
    | ret value => exact ⟨value, rfl, by simpa [result] using checked⟩
    | vis effect continuation => simp [result] at checked
    | div => simp [result] at checked
  obtain ⟨candidate, selected, exact⟩ := returned
  rw [ProductionVifeTransforms.nonmetric_exact splitFirst coding byte first chain candidate selected]
  simp only [spec_ok]
  split
  · exact exact
  · rfl

theorem candidate_delta (coding : ValueInformationCoding) (byte : U8) (first : Option U8)
    (units : Units) (delta : Int) (found : candidates coding byte first = some (units, delta)) :
    -3 ≤ delta ∧ delta ≤ 3 := by
  cases coding with
  | Primary =>
    simp only [candidates, primary] at found
    split_ifs at found
    all_goals simp_all
    all_goals omega
  | AlternateVIFExtension =>
    cases first with
    | none => simp [candidates] at found
    | some firstByte =>
      simp only [candidates, Option.bind_some, alternate] at found
      split_ifs at found
      simp_all
      omega
  | _ => simp [candidates] at found

#print axioms candidate_delta
#print axioms selected_units
#print axioms candidates_exact

end ProductionNonmetricRows
