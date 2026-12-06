import StrictAfl

open Aeneas Aeneas.Std Result m_bus_core m_bus_core.authentication

namespace StrictAflPolicyProof

theorem strict_result (input : Slice U8) :
    AuthenticationHeader.parse_strict input = (do
      let parsed ← AuthenticationHeader.parse input
      match parsed with
      | .Err error => ok (.Err error)
      | .Ok header =>
        match header.message_length with
        | none => ok (.Ok header)
        | some _ => ok (.Err (.InvalidPayload (toStr "AFL message length")))) := by
  unfold AuthenticationHeader.parse_strict
  congr 1
  funext parsed
  cases parsed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok header =>
    cases size : header.message_length <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some, size]

theorem accepted_iff (input : Slice U8) (header : AuthenticationHeader) :
    AuthenticationHeader.parse_strict input = ok (.Ok header) ↔
      AuthenticationHeader.parse input = ok (.Ok header) ∧ header.message_length = none := by
  rw [strict_result]
  cases outcome : AuthenticationHeader.parse input using Result.cases with
  | ret value =>
    cases value with
    | Err error => simp
    | Ok result =>
      cases size : result.message_length <;> simp [size] <;>
        rintro rfl <;> simp [size]
  | _ => simp

end StrictAflPolicyProof
