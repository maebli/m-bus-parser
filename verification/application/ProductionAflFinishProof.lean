import ProductionAflModeProof
import ProductionAuthenticationProof
import ProductionAuthPublicDispatchProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core application_message

namespace ProductionAflFinish

abbrev Failure := ApplicationLayerError.InvalidPayload (toStr "authenticated security mode")

abbrev modeAllowed (header : ShortTplHeader) : Prop :=
  let mode := header.configuration_field.raw.val / 256 % 32
  mode = 7 ∨ mode = 10 ∨ mode = 13

private theorem mode_correct (header : ShortTplHeader) :
    UserDataBlock.proof_check_authentication_mode header =
      ok (if modeAllowed header then .Ok () else .Err Failure) := by
  suffices spec : UserDataBlock.proof_check_authentication_mode header ⦃ result =>
      result = (if modeAllowed header then core.result.Result.Ok () else core.result.Result.Err Failure) ⦄ by
    cases evaluated : UserDataBlock.proof_check_authentication_mode header using Result.cases <;>
      simp_all [spec_ok]
  unfold UserDataBlock.proof_check_authentication_mode
  apply spec_bind (Oms501.configurationMode header.configuration_field)
  rintro mode ⟨⟨bits, exactBits, value⟩, _⟩
  rw [exactBits, bind_ok]
  have eq (n : U8) : bits = n ↔ header.configuration_field.raw.val / 256 % 32 = n.val := by
    constructor
    · intro same
      rw [← value, same]
    · intro same
      exact UScalar.eq_of_val_eq (value.trans same)
  split
  · simp [modeAllowed, ← value, spec_ok]; decide
  · simp [modeAllowed, ← value, spec_ok]; decide
  · simp [modeAllowed, ← value, spec_ok]; decide
  · rename_i _ wrong7 wrong10 wrong13
    have no : ¬ modeAllowed header := by
      rintro (value7 | value10 | value13)
      · exact wrong7 ((eq 7#u8).2 value7)
      · exact wrong10 ((eq 10#u8).2 value10)
      · exact wrong13 ((eq 13#u8).2 value13)
    simp [no, spec_ok]

def selectedHeader : TransportHeader → Option ShortTplHeader
  | .None => none
  | .Short header => some header
  | .Long header => some header.short_tpl_header

def attach (data : Slice U8) (block : UserDataBlock) :
    core.result.Result UserDataBlock ApplicationLayerError :=
  match block with
  | .VariableDataStructureWithLongTplHeader ell _ header payload =>
    if modeAllowed header.short_tpl_header then
      .Ok (.VariableDataStructureWithLongTplHeader ell (some data) header payload)
    else .Err Failure
  | .VariableDataStructureWithShortTplHeader ell _ header payload =>
    if modeAllowed header then
      .Ok (.VariableDataStructureWithShortTplHeader ell (some data) header payload)
    else .Err Failure
  | .ApplicationMessage message =>
    match selectedHeader message.transport_header with
    | some header =>
      if modeAllowed header then .Ok (.ApplicationMessage { message with authentication := some data })
      else .Err Failure
    | none => .Err Failure
  | _ => .Err Failure

set_option linter.unusedSimpArgs false in
theorem exact (data : Slice U8) (block : UserDataBlock) :
    UserDataBlock.proof_finish_authentication data block = ok (attach data block) := by
  cases block <;> simp [UserDataBlock.proof_finish_authentication, attach, mode_correct]
  all_goals
    try split <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next message =>
    unfold UserDataBlock.proof_finish_application_message
    cases transport : message.transport_header with
    | None =>
      simp [transport, TransportHeader.short_header, selectedHeader, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Short header =>
      by_cases allowed : modeAllowed header <;>
        simp [transport, TransportHeader.short_header, selectedHeader, mode_correct, allowed,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Long header =>
      by_cases allowed : modeAllowed header.short_tpl_header <;>
        simp [transport, TransportHeader.short_header, selectedHeader, mode_correct, allowed,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

noncomputable def dispatch (data : Slice U8) (strict : Bool) : Result ProductionAuthentication.Application := do
  let header ← authentication.AuthenticationHeader.parse data
  match if strict then ProductionAuthentication.policy header else header with
  | .Err error => ok (.Err error)
  | .Ok fields =>
    let nested ← UserDataBlock.parse fields.transport strict
    match nested with
    | .Err error => ok (.Err error)
    | .Ok block => ok (attach data block)

theorem dispatch_exact (data : Slice U8) (strict : Bool) :
    UserDataBlock.parse_authenticated data strict = dispatch data strict := by
  have finish : UserDataBlock.proof_finish_authentication = fun data block => ok (attach data block) :=
    funext fun data => funext (exact data)
  rw [ProductionAuthentication.dispatch_exact]
  unfold ProductionAuthentication.dispatch dispatch
  rw [finish]
  rfl

theorem public_dispatch (data : Slice U8) (strict : Bool)
    (head : data.val.head? = some 0x90#u8) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      dispatch data strict := by
  have first := ProductionPublicDispatch.first_byte data
  have marker := ProductionPublicDispatch.authentication_marker data
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ProductionAuthentication.compatible_exact data head first marker]
    exact (ProductionAuthentication.dispatch_exact data false).symm.trans (dispatch_exact data false)
  · simp only [↓reduceIte]
    rw [ProductionAuthentication.strict_exact data head first marker]
    exact (ProductionAuthentication.dispatch_exact data true).symm.trans (dispatch_exact data true)

#print axioms public_dispatch
#print axioms exact

end ProductionAflFinish
