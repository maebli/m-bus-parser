import WiredAflModeProof
import WiredRootRecordSelectionConfiguration
import WiredProductionTplDecryptProof
import WiredShortTplDispatcherProof
import WiredMode7CbcCompositionProof
import WiredMode10SetupProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open m_bus_parser.m_bus_core.authentication m_bus_parser.m_bus_core.decryption
open m_bus_parser.m_bus_core.decryption.mode7 m_bus_parser.m_bus_core.decryption.mode10

namespace ProductionAflWorkerDispatch

private theorem encrypted {field : ConfigurationField}
    (mode : field.raw.val / 256 % 32 = 7 ∨ field.raw.val / 256 % 32 = 10) :
    field.is_encrypted = ok true := by
  rw [RootRecordSelection.configuration_exact]
  rcases mode with mode | mode <;> simp [RootRecordSelection.encrypted, mode]

private theorem configured {field : ConfigurationField}
    (mode : field.raw.val / 256 % 32 = 7 ∨ field.raw.val / 256 % 32 = 10) :
    field.security_mode = ok (if field.raw.val / 256 % 32 = 7 then
      .AesCbc128IvZero else .AesCcm128) := by
  have spec := Oms501.configurationMode field
  cases decoded : field.security_mode with
  | div => simp [decoded] at spec
  | vis event resume => simp [decoded] at spec
  | ret kind =>
    rw [decoded, spec_ok] at spec
    change ok kind = _
    rcases mode with mode | mode
    · rw [ite_eq_left mode, spec.2.2.2.1 mode]
    · rw [ite_eq_right (by omega), spec.2.2.2.2.1 mode]

noncomputable def decrypt {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (bytes : Slice U8) (auth : AuthenticationHeader) (provider : K)
    (manufacturer : ManufacturerCode) (identification : U32) (version : U8)
    (device : DeviceType) (output : Slice U8) : Result ShortTplDispatcher.Outcome := do
  let ci ← ControlInformation.from header.control_information
  match ci with
  | .Err _ => ok (.Err .UnknownEncryptionState, output)
  | .Ok information =>
    let direction ← Direction.Insts.CoreConvertFromControlInformation.from information
    let fromMeter := ShortTplDispatcher.fromMeter direction
    if header.configuration_field.raw.val / 256 % 32 = 7 then
      Mode7Worker.expected keys Mode7Preflight.expected Mode7AflCrypto.verify
        (Mode7CipherRoute.expected Mode7AflCrypto.derive (AesCbcWorker.expected proof_aes_cbc_blocks)
          Mode7Payload.proof_finish_plain)
        ⟨bytes, ⟨manufacturer, identification, version, device, .AesCbc128IvZero, header.access_number⟩,
          header.configuration_field, fromMeter, auth⟩ provider output
    else
      Mode10Worker.expected keys
        (Mode10Output.expected Mode10Payload.proof_setup Mode10Setup.openExpected)
        ⟨bytes, ⟨manufacturer, identification, version, device, .AesCcm128, header.access_number⟩,
          header.control_information, header.status, header.configuration_field, fromMeter⟩ provider output

private theorem worker {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (bytes : Slice U8) (auth : AuthenticationHeader) (provider : K)
    (manufacturer : ManufacturerCode) (identification : U32) (version : U8)
    (device : DeviceType) (output : Slice U8) :
    header.decrypt_payload keys bytes ⟨manufacturer, identification, version, device,
        (if header.configuration_field.raw.val / 256 % 32 = 7 then .AesCbc128IvZero else .AesCcm128),
        header.access_number⟩ (some auth) provider output =
      decrypt keys header bytes auth provider manufacturer identification version device output := by
  rw [ShortTplDispatcher.exact keys _ _ rfl rfl]
  unfold decrypt
  split
  · simp [ShortTplDispatcher.expected, AesCbcWorker.public_exact]
    rfl
  · simp [ShortTplDispatcher.expected, Mode10Setup.public_exact]
    rfl

theorem short {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (bytes afl : Slice U8) (auth : AuthenticationHeader)
    (accepted : AuthenticationHeader.parse afl = ok (.Ok auth))
    (mode : header.configuration_field.raw.val / 256 % 32 = 7 ∨
      header.configuration_field.raw.val / 256 % 32 = 10)
    (provider : K) (manufacturer : ManufacturerCode) (identification : U32)
    (version : U8) (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys
        (.VariableDataStructureWithShortTplHeader none (some afl) header bytes)
        provider manufacturer identification version device output =
      decrypt keys header bytes auth provider manufacturer identification version device output := by
  rw [ProductionTplDecrypt.contextual_exact keys _ _ rfl rfl]
  simpa [ProductionTplDecrypt.withContext, ProductionTplDecrypt.route,
    ProductionTplDecrypt.decodeAuthentication, accepted, encrypted mode, configured mode, bind_ok]
    using worker keys header bytes auth provider manufacturer identification version device output

theorem long {K : Type} (keys : KeyProvider K) (header : LongTplHeader)
    (bytes afl : Slice U8) (auth : AuthenticationHeader)
    (accepted : AuthenticationHeader.parse afl = ok (.Ok auth))
    (mode : header.short_tpl_header.configuration_field.raw.val / 256 % 32 = 7 ∨
      header.short_tpl_header.configuration_field.raw.val / 256 % 32 = 10)
    (manufacturer : ManufacturerCode) (identified : header.manufacturer = .Ok manufacturer)
    (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys
        (.VariableDataStructureWithLongTplHeader none (some afl) header bytes) provider output =
      decrypt keys header.short_tpl_header bytes auth provider manufacturer
        header.identification_number.number header.version header.device_type output := by
  rw [ProductionTplDecrypt.bare_exact keys _ _ rfl rfl]
  simpa [ProductionTplDecrypt.bare, ProductionTplDecrypt.route, ProductionTplDecrypt.fromLong,
    ProductionTplDecrypt.decodeAuthentication, accepted, encrypted mode, configured mode, identified, bind_ok]
    using worker keys header.short_tpl_header bytes auth provider manufacturer
      header.identification_number.number header.version header.device_type output

theorem long_ignores_supplied_identity {K : Type} (keys : KeyProvider K) (header : LongTplHeader)
    (bytes afl : Slice U8) (provider : K) (manufacturer : ManufacturerCode) (identification : U32)
    (version : U8) (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys
        (.VariableDataStructureWithLongTplHeader none (some afl) header bytes)
        provider manufacturer identification version device output =
      UserDataBlock.decrypt_variable_data keys
        (.VariableDataStructureWithLongTplHeader none (some afl) header bytes) provider output := by
  rw [ProductionTplDecrypt.contextual_exact keys _ _ rfl rfl,
    ProductionTplDecrypt.bare_exact keys _ _ rfl rfl]
  rfl

theorem long_invalid_manufacturer {K : Type} (keys : KeyProvider K) (header : LongTplHeader)
    (bytes afl : Slice U8)
    (mode : header.short_tpl_header.configuration_field.raw.val / 256 % 32 = 7 ∨
      header.short_tpl_header.configuration_field.raw.val / 256 % 32 = 10)
    (error : ApplicationLayerError) (invalid : header.manufacturer = .Err error)
    (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys
        (.VariableDataStructureWithLongTplHeader none (some afl) header bytes) provider output =
      ok (.Err .DecryptionFailed, output) := by
  rw [ProductionTplDecrypt.bare_exact keys _ _ rfl rfl]
  simp [ProductionTplDecrypt.bare, ProductionTplDecrypt.route, ProductionTplDecrypt.fromLong,
    encrypted mode, configured mode, invalid, bind_ok]

theorem mode_of_wire {header : ShortTplHeader} (low high : U8)
    (configuration : header.configuration_field.raw.val = low.val + 256 * high.val)
    (mode : high.val % 32 = 7 ∨ high.val % 32 = 10) :
    header.configuration_field.raw.val / 256 % 32 = 7 ∨
      header.configuration_field.raw.val / 256 % 32 = 10 := by
  have lowBound : low.val < 256 := by scalar_tac
  have highByte : header.configuration_field.raw.val / 256 = high.val := by omega
  simpa [highByte] using mode

#print axioms long_ignores_supplied_identity
#print axioms long_invalid_manufacturer

end ProductionAflWorkerDispatch
