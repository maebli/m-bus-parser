import Mode7CipherRouteProof
import Mode7CompositionProof

open Aeneas Aeneas.Std Result m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7EncryptedComposition

theorem public_exact {K : Type} (keys : KeyProvider K)
    (verify : Mode7Worker.VerifyMac) (derive : Mode7CipherRoute.Derive) (cbc : Mode7CipherRoute.Cbc)
    (mac_contract : afl.verify_afl_cmac = verify)
    (derive_contract : afl.ephemeral_key = derive)
    (cbc_contract : decrypt_aes_cbc_into = cbc)
    (payload : Mode7Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode7Worker.expected keys Mode7Preflight.expected verify
        (Mode7CipherRoute.expected derive cbc Mode7Payload.proof_finish_plain)
        payload provider output :=
  Mode7Composition.public_exact keys verify _ mac_contract
    (Mode7CipherRoute.exact derive cbc _ derive_contract cbc_contract rfl) payload provider output

#print axioms public_exact

end Mode7EncryptedComposition
