import Mode7PreflightProof
import Mode7WorkerProof

open Aeneas Aeneas.Std Result m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7Composition

theorem public_exact {K : Type} (keys : KeyProvider K)
    (verify : Mode7Worker.VerifyMac) (finish : Mode7Worker.Finish)
    (mac_contract : afl.verify_afl_cmac = verify)
    (decrypt_contract : Mode7Payload.proof_finish_encrypted = finish)
    (payload : Mode7Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode7Worker.expected keys Mode7Preflight.expected verify finish payload provider output :=
  Mode7Worker.public_exact keys _ verify finish (funext Mode7Preflight.exact)
    mac_contract decrypt_contract payload provider output

#print axioms public_exact

end Mode7Composition
