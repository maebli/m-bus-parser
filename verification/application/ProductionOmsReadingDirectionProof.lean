import OmsReadingDirection
import OmsDirection
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result m_bus_oms_rules

namespace ProductionOmsReadingDirection

set_option maxHeartbeats 4000000 in
theorem direction (byte : U8) : layers.uplink_ci byte = ok (OmsDirection.table1 false true byte.val) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> rfl

def permits (outer application : Option U8) : Bool :=
  let selected := application.orElse fun _ => outer
  decide (selected.bind (fun byte => OmsDirection.table1 false true byte.val) ≠ some false)

private theorem cmp (value : Option Bool) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqBool)
      value (some false) = ok (decide (value ≠ some false)) := by
  cases value with
  | none =>
    change (ok _ >>= _) = _
    rw [bind_tc_ok, show read_discriminant (some false) = 1#isize from rfl]
    simp
  | some b => cases b <;> (change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl)

theorem readings_possible (fields : layers.LayerFields) :
    fields.readings_possible = ok (permits fields.outer_ci fields.application_ci) := by
  unfold layers.LayerFields.readings_possible permits
  cases inner : fields.application_ci with
  | none =>
    cases outer : fields.outer_ci with
    | none => simp [core.option.Option.or, core.option.Option.and_then, cmp]
    | some byte =>
      simp [core.option.Option.or, core.option.Option.and_then,
        P.Insts.CoreOpsFunctionFnOnceTupleU8OptionBool.call_once, direction, cmp]
  | some byte =>
    simp [core.option.Option.or, core.option.Option.and_then,
      P.Insts.CoreOpsFunctionFnOnceTupleU8OptionBool.call_once, direction, cmp]

#print axioms direction
#print axioms readings_possible

end ProductionOmsReadingDirection
