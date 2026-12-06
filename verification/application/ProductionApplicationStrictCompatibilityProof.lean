import ProductionApplicationEntryProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open ProductionApplicationEntry

namespace ProductionApplicationStrictCompatibility

def hasNestedAfl : ControlInformation → Bool
  | .ExtendedLinkLayerI | .ExtendedLinkLayerII | .ExtendedLinkLayerIII => true
  | _ => false

def isEll (ci : U8) : Bool := 0x8C ≤ ci.val && ci.val ≤ 0x8E

def direct (bytes : List U8) : Bool :=
  match bytes.head? with
  | none => true
  | some ci => ci != 0x90#u8 && !isEll ci

set_option maxHeartbeats 4000000 in
private theorem layers (ci : U8) :
    ControlInformation.from ci ⦃ fun result => (match result with | .Ok k => hasNestedAfl k | .Err _ => false) = isEll ci ⦄ := by
  obtain ⟨⟨n⟩⟩ := ci
  change Fin 256 at n
  fin_cases n <;> first
    | apply (spec_ok _).2; rfl
    | change (ok _ >>= _) ⦃ _ ⦄; rw [bind_tc_ok]; apply (spec_ok _).2; rfl

private theorem selected_direct (data : Slice U8) (ci : U8) (ordinary : isEll ci = false) :
    controlOutcome data ci ⦃ fun result => (match result with | .Ok k => hasNestedAfl k | .Err _ => false) = false ⦄ := by
  have spec := layers ci
  rw [ordinary] at spec
  unfold controlOutcome
  split
  · split <;> first | exact spec | exact (spec_ok _).2 rfl
  · split <;> first | exact spec | exact (spec_ok _).2 rfl
  · exact spec

theorem application_agrees (data : Slice U8) (ordinary : direct data.val = true) :
    ProductionApplicationEntry.outcome data true = ProductionApplicationEntry.outcome data false := by
  unfold ProductionApplicationEntry.outcome
  cases head : data.val.head? with
  | none => rfl
  | some ci =>
    have h : ci ≠ 0x90#u8 ∧ isEll ci = false := by simpa [direct, head] using ordinary
    simp only [h.1, ↓reduceIte]
    have checked := selected_direct data ci h.2
    cases ran : controlOutcome data ci with
    | div => simp [ran] at checked
    | vis _ _ => simp [ran] at checked
    | ret result =>
      rw [ran, spec_ok] at checked
      simp only [bind_ok]
      cases result with
      | Err err => rfl
      | Ok kind =>
        cases kind <;> first | rfl | contradiction

theorem public_application_agrees (data : Slice U8) (ordinary : direct data.val = true)
    (first : FirstLaw data) (marker : AuthMarkerLaw data) :
    parse_application_layer_strict_afl data = parse_application_layer data := by
  rw [strict_afl_exact data first marker, compatible_exact data first marker]
  exact application_agrees data ordinary

#print axioms application_agrees
#print axioms public_application_agrees

end ProductionApplicationStrictCompatibility
