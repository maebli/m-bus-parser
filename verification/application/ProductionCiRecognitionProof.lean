import WiredProductionApplicationEntryProof
import OmsCiProfile
import OmsDirection
import Mathlib.Tactic.FinCases

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core

namespace ProductionCiRecognition

def recognized (n : Nat) : Bool := (OmsDirection.implemented () () n).isSome

def rejection (byte : U8) : Result (Option ApplicationLayerError) := do
  let control ← ControlInformation.from byte
  match control with
  | .Ok _ => ok none
  | .Err err => ok (some err)

set_option maxHeartbeats 4000000 in
theorem rejection_exact (byte : U8) :
    rejection byte = ok (if recognized byte.val then none else some (.InvalidControlInformation byte)) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  unfold rejection
  fin_cases n <;> first
    | change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl
    | change ((ok _ >>= _) >>= _) = _; rw [bind_tc_ok, bind_tc_ok]; rfl

theorem error_exact (ci : U8) (unknown : recognized ci.val = false) :
    ControlInformation.from ci = ok (.Err (.InvalidControlInformation ci)) := by
  have status := rejection_exact ci
  unfold rejection at status
  rw [unknown] at status
  cases ran : ControlInformation.from ci with
  | div => simp [ran] at status
  | vis _ _ => simp [ran] at status
  | ret parsed =>
    cases parsed with
    | Ok value => simp [ran] at status
    | Err err => simpa [ran] using status

theorem recognized_iff (ci : U8) :
    recognized ci.val = true ↔ ∃ control, ControlInformation.from ci = ok (.Ok control) := by
  have checked := rejection_exact ci
  unfold rejection at checked
  cases ran : ControlInformation.from ci with
  | div => simp [ran] at checked
  | vis _ _ => simp [ran] at checked
  | ret result =>
    cases result <;> cases h : recognized ci.val <;> simp_all

theorem rejected_application (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (wire : body.val = ci :: tail) (unknown : recognized ci.val = false) :
    ProductionApplicationEntry.outcome body strict = ok (.Err (.InvalidControlInformation ci)) := by
  have auth : ci ≠ 0x90#u8 := by rintro rfl; contradiction
  have chosen : ProductionApplicationEntry.controlOutcome body ci = ControlInformation.from ci := by
    unfold ProductionApplicationEntry.controlOutcome
    split
    · contradiction
    · contradiction
    · rfl
  simp [ProductionApplicationEntry.outcome, wire, auth, chosen, error_exact ci unknown]

def applicableRecognized (profile : OmsCiTable.Profile) : List Nat :=
  OmsCiTable.table1.filter (fun n => OmsCiTable.applicable profile n && recognized n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem counts :
    ((List.range 256).filter recognized).length = 104 ∧
    applicableRecognized .wired = OmsCiTable.table1.filter (OmsCiTable.applicable .wired) ∧
    (applicableRecognized .wired).length = 43 ∧
    applicableRecognized .wirelessModeC = OmsCiTable.table1.filter (OmsCiTable.applicable .wirelessModeC) ∧
    (applicableRecognized .wirelessModeC).length = 37 := by decide

#print axioms rejection_exact
#print axioms counts

end ProductionCiRecognition
