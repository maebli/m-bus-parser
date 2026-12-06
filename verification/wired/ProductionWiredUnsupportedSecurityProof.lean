import WiredProductionTplDecryptProof
import WiredShortTplDispatcherProof
import WiredGenericDecryptProof
import WiredAesCbcWorkerProof
import WiredAflModeProof
import WiredRootRecordSelectionConfiguration

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core m_bus_core.decryption
open m_bus_core.authentication

namespace ProductionWiredUnsupportedSecurity

def unsupported (mode : SecurityMode) : Prop :=
  mode ≠ .NoEncryption ∧ mode ≠ .AesCbc128IvNonZero ∧ mode ≠ .AesCbc128IvZero ∧ mode ≠ .AesCcm128

def wireUnsupported (field : ConfigurationField) : Prop :=
  let code := field.raw.val / 256 % 32
  code ≠ 0 ∧ code ≠ 5 ∧ code ≠ 7 ∧ code ≠ 10

theorem configuration (field : ConfigurationField) (wire : wireUnsupported field) :
    ∃ mode, field.security_mode = ok mode ∧ unsupported mode ∧ field.is_encrypted = ok true := by
  have decoded := Oms501.configurationMode field
  have encrypted : field.is_encrypted = ok true := by
    obtain ⟨noZero, noFive, _, _⟩ := wire
    rw [RootRecordSelection.configuration_exact]
    simp [RootRecordSelection.encrypted, noZero, noFive]
  cases evaluated : field.security_mode using Result.cases with
  | div => simp [evaluated] at decoded
  | vis effect next => simp [evaluated] at decoded
  | ret mode =>
    rw [evaluated, spec_ok] at decoded
    obtain ⟨bits, encoded, bitValue⟩ := decoded.1
    refine ⟨mode, rfl, ?_, encrypted⟩
    obtain ⟨noZero, noFive, noSeven, noTen⟩ := wire
    have excluded (kind : SecurityMode) (number : U8) (actual : kind.to_bits = ok number)
        (different : field.raw.val / 256 % 32 ≠ number.val) : mode ≠ kind := by
      intro same
      rw [same, actual] at encoded
      have : number = bits := by simpa only [Result.ok.injEq] using encoded
      exact different (by rw [this, bitValue])
    exact ⟨excluded .NoEncryption 0#u8 rfl noZero,
      excluded .AesCbc128IvNonZero 5#u8 rfl noFive,
      excluded .AesCbc128IvZero 7#u8 rfl noSeven,
      excluded .AesCcm128 10#u8 rfl noTen⟩

def outcome (mode : SecurityMode) (lookup : core.result.Result (Slice U8) DecryptionError) (output : Slice U8) :
    ProductionDecrypt.Outcome :=
  match lookup with
  | .Err error => (.Err error, output)
  | .Ok _ => (.Err (.UnsupportedMode mode), output)

theorem dispatcher {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data output : Slice U8) (context : KeyContext) (authentication : Option AuthenticationHeader)
    (provider : K) (mode : unsupported context.security_mode) :
    header.decrypt_payload keys data context authentication provider output =
      (do
        let lookup ← keys.get_key provider context
        ok (outcome context.security_mode lookup output)) := by
  rw [ShortTplDispatcher.exact keys _ _ rfl rfl]
  rcases context with ⟨manufacturer, identification, version, device, security, access⟩
  cases security <;> simp [unsupported] at mode <;> simp only [ShortTplDispatcher.expected]
  all_goals
    rw [ProductionDecrypt.public_exact keys provider _ _ rfl (AesCbcWorker.exact _ rfl)]
    unfold ProductionDecrypt.expected
    congr 1
    funext lookup
    cases lookup <;> rfl

theorem short {K : Type} (keys : KeyProvider K) (header : ShortTplHeader) (data : Slice U8)
    (mode : SecurityMode) (configured : header.configuration_field.security_mode = ok mode)
    (encrypted : header.configuration_field.is_encrypted = ok true) (unsupported_mode : unsupported mode)
    (provider : K) (manufacturer : ManufacturerCode) (identification : U32) (version : U8)
    (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys
        (.VariableDataStructureWithShortTplHeader none none header data)
        provider manufacturer identification version device output =
      (do
        let lookup ← keys.get_key provider ⟨manufacturer, identification, version, device, mode, header.access_number⟩
        ok (outcome mode lookup output)) := by
  rw [ProductionTplDecrypt.contextual_exact keys _ _ rfl rfl]
  simpa [ProductionTplDecrypt.withContext, ProductionTplDecrypt.route, encrypted, configured,
    ProductionTplDecrypt.decodeAuthentication, bind_ok] using
      dispatcher keys header data output ⟨manufacturer, identification, version, device, mode, header.access_number⟩
        none provider unsupported_mode

theorem long {K : Type} (keys : KeyProvider K) (header : LongTplHeader) (data : Slice U8)
    (mode : SecurityMode) (configured : header.short_tpl_header.configuration_field.security_mode = ok mode)
    (encrypted : header.short_tpl_header.configuration_field.is_encrypted = ok true)
    (unsupported_mode : unsupported mode) (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys
        (.VariableDataStructureWithLongTplHeader none none header data) provider output =
      match header.manufacturer with
      | .Err _ => ok (.Err .DecryptionFailed, output)
      | .Ok manufacturer =>
        let context : KeyContext :=
          ⟨manufacturer, header.identification_number.number, header.version, header.device_type,
            mode, header.short_tpl_header.access_number⟩
        (do
          let lookup ← keys.get_key provider context
          ok (outcome mode lookup output)) := by
  rw [ProductionTplDecrypt.bare_exact keys _ _ rfl rfl]
  simp [ProductionTplDecrypt.bare, ProductionTplDecrypt.route, ProductionTplDecrypt.fromLong,
    encrypted, configured, ProductionTplDecrypt.decodeAuthentication, bind_ok]
  cases header.manufacturer with
  | Err error => rfl
  | Ok manufacturer =>
    exact dispatcher keys header.short_tpl_header data output
      ⟨manufacturer, header.identification_number.number, header.version, header.device_type,
        mode, header.short_tpl_header.access_number⟩ none provider unsupported_mode

#print axioms configuration
#print axioms short
#print axioms long

end ProductionWiredUnsupportedSecurity
