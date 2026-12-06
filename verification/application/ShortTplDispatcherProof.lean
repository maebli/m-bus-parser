import ProductionShortTplDecrypt

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.authentication m_bus_application_layer.m_bus_core.decryption
open m_bus_application_layer.m_bus_core.decryption.mode7 m_bus_application_layer.m_bus_core.decryption.mode10

namespace ShortTplDispatcher

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8

def fromMeter : Direction → Bool
  | .SlaveToMaster => true
  | .MasterToSlave => false

abbrev Mode5Call (K : Type) :=
  ShortTplHeader → Slice U8 → KeyContext → K → Slice U8 → Result Outcome

abbrev GenericCall (K : Type) := EncryptedPayload → K → Slice U8 → Result Outcome

noncomputable def expected {K : Type} (keys : KeyProvider K)
    (mode5 : Mode5Call K) (generic : GenericCall K) (header : ShortTplHeader) (data : Slice U8)
    (context : KeyContext) (authentication : Option AuthenticationHeader) (provider : K)
    (output : Slice U8) : Result Outcome :=
  match context.security_mode with
  | .AesCbc128IvZero =>
    match authentication with
    | none => ok (.Err .UnsupportedConfiguration, output)
    | some authentication => do
      let parsed ← ControlInformation.from header.control_information
      match parsed with
      | .Err _ => ok (.Err .UnknownEncryptionState, output)
      | .Ok ci =>
        let d ← Direction.Insts.CoreConvertFromControlInformation.from ci
        Mode7Payload.decrypt_into keys
          ⟨data, context, header.configuration_field, fromMeter d, authentication⟩ provider output
  | .AesCcm128 => do
    let parsed ← ControlInformation.from header.control_information
    match parsed with
    | .Err _ => ok (.Err .UnknownEncryptionState, output)
    | .Ok ci =>
      let d ← Direction.Insts.CoreConvertFromControlInformation.from ci
      Mode10Payload.decrypt_into keys
        ⟨data, context, header.control_information, header.status, header.configuration_field, fromMeter d⟩
        provider output
  | .AesCbc128IvNonZero => mode5 header data context provider output
  | _ => generic ⟨data, context⟩ provider output

private theorem meter_exact (d : Direction) :
    (match d with
    | .SlaveToMaster => (ok true : Result Bool)
    | .MasterToSlave => ok false) = ok (fromMeter d) := by cases d <;> simp [fromMeter]

set_option linter.unusedSimpArgs false in
theorem exact {K : Type} (keys : KeyProvider K)
    (mode5 : Mode5Call K) (generic : GenericCall K)
    (mode5_contract : ShortTplHeader.proof_decrypt_mode5 keys = mode5)
    (generic_contract : EncryptedPayload.decrypt_into keys = generic)
    (header : ShortTplHeader) (data : Slice U8)
    (context : KeyContext) (authentication : Option AuthenticationHeader) (provider : K)
    (output : Slice U8) :
    header.decrypt_payload keys data context authentication provider output =
      expected keys mode5 generic header data context authentication provider output := by
  unfold ShortTplHeader.decrypt_payload expected
  rw [mode5_contract, generic_contract]
  rcases context with ⟨manufacturer, identification, version, device, security, access⟩
  cases security <;>
    simp [ SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq, SecurityMode.read_discriminant,
      EncryptedPayload.new]
  case' AesCbc128IvZero =>
    cases authentication <;> simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals
    congr 1
    funext ci
    cases ci <;> simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, meter_exact,
      m_bus_application_layer._.StatusField.bits, m_bus_application_layer._.InternalBitFlags.bits,
      ShortTplHeader.decrypt_payload.closure.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError,
      ShortTplHeader.decrypt_payload.closure.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError.call_once,
      ShortTplHeader.decrypt_payload.closure_1.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError,
      ShortTplHeader.decrypt_payload.closure_1.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError.call_once]
  all_goals
    congr 1
    funext d
    cases d <;> simp [fromMeter, bind_ok]

#print axioms exact

end ShortTplDispatcher
