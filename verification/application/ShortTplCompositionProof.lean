import ProductionTplDecryptProof
import ShortTplDispatcherProof
import ShortTplMode5Proof
import ShortTplGenericProof
import ShortTplCompatibleAfl

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.authentication m_bus_application_layer.m_bus_core.decryption

namespace ShortTplComposition

theorem parse_auth_exact (data : Slice U8) :
    UserDataBlock.proof_decrypt_authentication (some data) ⦃ parsed =>
      (parsed.map fun h => AflHeaderProof.fields (.Ok h)) =
        match AflHeaderProof.expected data.val with
        | .Ok fields => some (.Ok fields)
        | .Err _ => none ⦄ := by
  unfold UserDataBlock.proof_decrypt_authentication
  apply spec_bind (AflHeaderProof.parse_correct data)
  intro result parsed
  rw [← parsed]
  cases result <;> simp [AflHeaderProof.fields, spec_ok]

abbrev Iv := EncryptedPayload → Result (Array U8 16#usize)
abbrev Cbc := Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result ProductionDecrypt.Outcome

noncomputable def spec {K : Type} (keys : KeyProvider K) (iv : Iv) (cbc : Cbc) :
    ProductionTplDecrypt.DecodePayload K :=
  ShortTplDispatcher.expected keys (ShortTplMode5.expected keys) (fun payload provider output => ProductionDecrypt.expected keys provider iv cbc payload output)

private theorem short_exact {K : Type} (keys : KeyProvider K) (iv : Iv) (cbc : Cbc)
    (iv_contract : EncryptedPayload._derive_iv = iv)
    (cbc_contract : decrypt_aes_cbc_into = cbc) :
    ShortTplHeader.decrypt_payload keys = spec keys iv cbc := by
  funext header data context authentication provider output
  apply ShortTplDispatcher.exact
  · funext h body ctx k dest
    exact ShortTplMode5.exact keys h body ctx k dest
  · funext payload k dest
    exact ProductionDecrypt.public_exact keys k iv cbc iv_contract cbc_contract payload dest

theorem public_bare_exact {K : Type} (keys : KeyProvider K) (iv : Iv) (cbc : Cbc)
    (iv_contract : EncryptedPayload._derive_iv = iv)
    (cbc_contract : decrypt_aes_cbc_into = cbc)
    (block : UserDataBlock) (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys block provider output =
      ProductionTplDecrypt.bare (spec keys iv cbc) AuthenticationHeader.parse block provider output :=
  ProductionTplDecrypt.bare_exact keys _ _ rfl (short_exact keys iv cbc iv_contract cbc_contract)
    block provider output

theorem public_contextual_exact {K : Type} (keys : KeyProvider K) (iv : Iv) (cbc : Cbc)
    (iv_contract : EncryptedPayload._derive_iv = iv)
    (cbc_contract : decrypt_aes_cbc_into = cbc)
    (block : UserDataBlock) (provider : K) (manufacturer : ManufacturerCode)
    (identification : U32) (version : U8) (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys block provider manufacturer identification version device output =
      ProductionTplDecrypt.withContext (spec keys iv cbc) AuthenticationHeader.parse
        block provider manufacturer identification version device output :=
  ProductionTplDecrypt.contextual_exact keys _ _ rfl (short_exact keys iv cbc iv_contract cbc_contract)
    block provider manufacturer identification version device output

#print axioms parse_auth_exact
#print axioms public_bare_exact
#print axioms public_contextual_exact

end ShortTplComposition
