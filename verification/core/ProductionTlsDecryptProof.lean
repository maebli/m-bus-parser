import ProductionTlsDecrypt

open Aeneas Aeneas.Std Result m_bus_core.decryption.mode13

namespace ProductionTlsDecrypt

abbrev Outcome := core.result.Result Usize Mode13Error × Slice U8

def requiredKeyBytes : TlsCipherSuite → Nat
  | .EcdheEcdsaAes128GcmSha256 => 16
  | .EcdheEcdsaAes256GcmSha384 => 32

theorem public_key_gate (payload : Mode13Payload) (session : TlsSession) (output : Slice U8)
    (decryptValidatedKey : Mode13Payload → TlsSession → Slice U8 → Result Outcome)
    (validated_key_contract : Mode13Payload.proof_decrypt_after_key = decryptValidatedKey) :
    payload.decrypt_into session output =
      if session.key.val.length = requiredKeyBytes session.cipher_suite then
        decryptValidatedKey payload session output
      else ok (.Err .InvalidKeyLength, output) := by
  unfold Mode13Payload.decrypt_into
  rw [validated_key_contract]
  cases session.cipher_suite <;> simp [TlsCipherSuite.key_len, requiredKeyBytes, Slice.len] <;> split <;> simp_all

theorem invalid_key_is_reported_before_decryption
    (payload : Mode13Payload) (session : TlsSession) (output : Slice U8)
    (invalid : session.key.val.length ≠ requiredKeyBytes session.cipher_suite) :
    payload.decrypt_into session output = ok (.Err .InvalidKeyLength, output) := by
  rw [public_key_gate payload session output _ rfl]
  simp [invalid]

#print axioms public_key_gate
#print axioms invalid_key_is_reported_before_decryption

end ProductionTlsDecrypt
