import ProductionAuthApplicationDispatchProof

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core authentication

namespace ProductionAuthentication

abbrev Parsed := core.result.Result AuthenticationHeader ApplicationLayerError

def policy (parsed : Parsed) : Parsed :=
  match parsed with
  | .Err error => .Err error
  | .Ok header =>
    match header.message_length with
    | none => .Ok header
    | some _ => .Err (.InvalidPayload (toStr "AFL message length"))

theorem exact_policy (data : Slice U8) :
    AuthenticationHeader.parse_strict data = (do
      let parsed ← AuthenticationHeader.parse data
      ok (policy parsed)) := by
  unfold AuthenticationHeader.parse_strict
  congr 1
  funext parsed
  cases parsed with
  | Err error => simp [policy, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok header => cases length : header.message_length <;>
      simp [policy, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some, length]

abbrev Application := core.result.Result UserDataBlock ApplicationLayerError

noncomputable def dispatch (data : Slice U8) (strict : Bool) : Result Application := do
  let header ← AuthenticationHeader.parse data
  match if strict then policy header else header with
  | .Err error => ok (.Err error)
  | .Ok fields =>
    let nested ← UserDataBlock.parse fields.transport strict
    match nested with
    | .Err error => ok (.Err error)
    | .Ok block => UserDataBlock.proof_finish_authentication data block

private theorem route (data : Slice U8) (strict : Bool) (checked : Parsed) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch checked
      match cf with
      | .Continue fields =>
        let result ← UserDataBlock.parse fields.transport strict
        let next ← core.result.Result.Insts.CoreOpsTry.branch result
        match next with
        | .Continue block => UserDataBlock.proof_finish_authentication data block
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            UserDataBlock (core.convert.FromSame ApplicationLayerError) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          UserDataBlock (core.convert.FromSame ApplicationLayerError) residual) =
    (match checked with
    | .Err error => ok (.Err error)
    | .Ok fields => do
      let nested ← UserDataBlock.parse fields.transport strict
      match nested with
      | .Err error => ok (.Err error)
      | .Ok block => UserDataBlock.proof_finish_authentication data block) := by
  cases checked with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok fields =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    congr 1
    funext nested
    cases nested <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dispatch_exact (data : Slice U8) (strict : Bool) :
    UserDataBlock.parse_authenticated data strict = dispatch data strict := by
  unfold UserDataBlock.parse_authenticated dispatch
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact funext (route data false)
  · simp only [↓reduceIte, exact_policy]
    change Std.bind (Std.bind (AuthenticationHeader.parse data) (fun parsed => ok (policy parsed))) _ = _
    rw [Std.bind_assoc]
    congr 1
    funext parsed
    simp only [bind_ok]
    exact route data true (policy parsed)

theorem public_dispatch (data : Slice U8) (strict : Bool)
    (head : data.val.head? = some 0x90#u8)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    UserDataBlock.parse data strict = dispatch data strict := by
  rw [ProductionApplicationEntry.parser_exact data strict first marker]
  simp [ProductionApplicationEntry.outcome, head, dispatch_exact]

theorem compatible_exact (data : Slice U8) (head : data.val.head? = some 0x90#u8)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    parse_application_layer data = dispatch data false :=
  public_dispatch data false head first marker

theorem strict_exact (data : Slice U8) (head : data.val.head? = some 0x90#u8)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    parse_application_layer_strict_afl data = dispatch data true :=
  public_dispatch data true head first marker

#print axioms compatible_exact
#print axioms strict_exact
#print axioms dispatch_exact

#print axioms exact_policy

end ProductionAuthentication
