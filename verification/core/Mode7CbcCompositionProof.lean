import Mode7AflCryptoProof
import AesCbcWorkerProof

open Aeneas Aeneas.Std Result m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace AesCbcWorker

theorem public_exact {K : Type} (keys : KeyProvider K) (payload : Mode7Payload)
    (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode7Worker.expected keys Mode7Preflight.expected Mode7AflCrypto.verify
        (Mode7CipherRoute.expected Mode7AflCrypto.derive (AesCbcWorker.expected proof_aes_cbc_blocks)
          Mode7Payload.proof_finish_plain)
        payload provider output := by
  rw [Mode7AflCrypto.public_exact, AesCbcWorker.exact _ rfl]

#print axioms public_exact

end AesCbcWorker
