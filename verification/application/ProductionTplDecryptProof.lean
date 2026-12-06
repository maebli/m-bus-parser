import ProductionTplDecrypt

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.authentication m_bus_application_layer.m_bus_core.decryption
open m_bus_application_layer.application_message

namespace ProductionTplDecrypt

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8
abbrev DecodeAuth := Slice U8 → Result (core.result.Result AuthenticationHeader ApplicationLayerError)
abbrev DecodePayload (K : Type) :=
  ShortTplHeader → Slice U8 → KeyContext → Option AuthenticationHeader → K → Slice U8 → Result Outcome

def decodeAuthentication (parse : DecodeAuth) (data : Option (Slice U8)) :
    Result (Option AuthenticationHeader) :=
  match data with
  | none => ok none
  | some wire => do
    let parsed ← parse wire
    match parsed with
    | .Ok authentication => ok (some authentication)
    | .Err _ => ok none

theorem authentication_exact (parse : DecodeAuth) (auth_contract : AuthenticationHeader.parse = parse)
    (data : Option (Slice U8)) :
    UserDataBlock.proof_decrypt_authentication data = decodeAuthentication parse data := by
  unfold UserDataBlock.proof_decrypt_authentication decodeAuthentication
  rw [auth_contract]
  cases data <;> rfl

inductive Route where
  | unknown
  | short (header : ShortTplHeader) (payload : Slice U8) (authentication : Option (Slice U8))
  | long (header : LongTplHeader) (payload : Slice U8) (authentication : Option (Slice U8))

def route : UserDataBlock → Route
  | .VariableDataStructureWithLongTplHeader _ auth header payload => .long header payload auth
  | .VariableDataStructureWithShortTplHeader _ auth header payload => .short header payload auth
  | .ApplicationMessage message =>
    match message.transport_header with
    | .None => .unknown
    | .Short header => .short header message.payload message.authentication
    | .Long header => .long header message.payload message.authentication
  | _ => .unknown

def fromLong {K : Type} (cipher : DecodePayload K) (parse : DecodeAuth)
    (header : LongTplHeader) (payload : Slice U8) (authentication : Option (Slice U8))
    (provider : K) (output : Slice U8) : Result Outcome := do
  let encrypted ← header.short_tpl_header.configuration_field.is_encrypted
  if encrypted then
    let mode ← header.short_tpl_header.configuration_field.security_mode
    match header.manufacturer with
    | .Err _ => ok (.Err .DecryptionFailed, output)
    | .Ok manufacturer =>
      let auth ← decodeAuthentication parse authentication
      cipher header.short_tpl_header payload
        ⟨manufacturer, header.identification_number.number, header.version, header.device_type,
          mode, header.short_tpl_header.access_number⟩ auth provider output
  else ok (.Err .NotEncrypted, output)

set_option linter.unusedSimpArgs false in
theorem long_exact {K : Type} (keys : KeyProvider K) (cipher : DecodePayload K)
    (parse : DecodeAuth) (auth_contract : AuthenticationHeader.parse = parse)
    (cipher_contract : ShortTplHeader.decrypt_payload keys = cipher)
    (header : LongTplHeader) (data : Slice U8) (auth : Option (Slice U8))
    (provider : K) (output : Slice U8) :
    UserDataBlock.proof_decrypt_long keys header data auth provider output =
      fromLong cipher parse header data auth provider output := by
  unfold UserDataBlock.proof_decrypt_long fromLong LongTplHeader.is_encrypted ShortTplHeader.is_encrypted
  rw [cipher_contract, authentication_exact parse auth_contract]
  cases header.manufacturer <;> simp [core.result.Result.map_err,
    UserDataBlock.proof_decrypt_long.closure.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError,
    UserDataBlock.proof_decrypt_long.closure.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorDecryptionError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def bare {K : Type} (cipher : DecodePayload K) (parse : DecodeAuth)
    (block : UserDataBlock) (provider : K) (output : Slice U8) : Result Outcome := do
  match route block with
  | .unknown => ok (.Err .UnknownEncryptionState, output)
  | .short header _ _ => do
    let encrypted ← header.configuration_field.is_encrypted
    if encrypted then
      ok (.Err .UnknownEncryptionState, output)
    else ok (.Err .NotEncrypted, output)
  | .long header data auth => fromLong cipher parse header data auth provider output

def withContext {K : Type} (cipher : DecodePayload K) (parse : DecodeAuth)
    (block : UserDataBlock) (provider : K) (manufacturer : ManufacturerCode)
    (identification : U32) (version : U8) (device : DeviceType) (output : Slice U8) :
    Result Outcome := do
  match route block with
  | .unknown => ok (.Err .UnknownEncryptionState, output)
  | .short header data authentication => do
    let encrypted ← header.configuration_field.is_encrypted
    if encrypted then
      let mode ← header.configuration_field.security_mode
      let auth ← decodeAuthentication parse authentication
      cipher header data ⟨manufacturer, identification, version, device, mode, header.access_number⟩
        auth provider output
    else ok (.Err .NotEncrypted, output)
  | .long header data auth => fromLong cipher parse header data auth provider output

set_option linter.unusedSimpArgs false in
theorem bare_exact {K : Type} (keys : KeyProvider K) (cipher : DecodePayload K)
    (parse : DecodeAuth) (auth_contract : AuthenticationHeader.parse = parse)
    (cipher_contract : ShortTplHeader.decrypt_payload keys = cipher)
    (block : UserDataBlock) (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys block provider output =
      bare cipher parse block provider output := by
  cases block <;> simp [UserDataBlock.decrypt_variable_data, bare, route, ShortTplHeader.is_encrypted,
    long_exact keys cipher parse auth_contract cipher_contract]
  rename_i message
  cases message.transport_header <;> simp [ShortTplHeader.is_encrypted,
    long_exact keys cipher parse auth_contract cipher_contract]

set_option linter.unusedSimpArgs false in
theorem contextual_exact {K : Type} (keys : KeyProvider K) (cipher : DecodePayload K)
    (parse : DecodeAuth) (auth_contract : AuthenticationHeader.parse = parse)
    (cipher_contract : ShortTplHeader.decrypt_payload keys = cipher)
    (block : UserDataBlock) (provider : K) (manufacturer : ManufacturerCode)
    (identification : U32) (version : U8) (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys block provider manufacturer identification version device output =
      withContext cipher parse block provider manufacturer identification version device output := by
  cases block <;> simp [UserDataBlock.decrypt_variable_data_with_context, withContext, route,
    ShortTplHeader.is_encrypted, authentication_exact parse auth_contract, cipher_contract,
    long_exact keys cipher parse auth_contract cipher_contract]
  rename_i message
  cases message.transport_header <;> simp [ShortTplHeader.is_encrypted,
    authentication_exact parse auth_contract, cipher_contract,
    long_exact keys cipher parse auth_contract cipher_contract]

#print axioms bare_exact
#print axioms contextual_exact

end ProductionTplDecrypt
