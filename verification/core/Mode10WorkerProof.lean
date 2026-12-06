import Mode10PreflightProof
import Mode10Bcd

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode10

namespace Mode10Worker

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8
abbrev Finish := Mode10Payload → ProofMode10 → Array U8 4#usize → Slice U8 → Slice U8 → Result Outcome

def expected {K : Type} (keys : KeyProvider K) (finish : Finish)
    (payload : Mode10Payload) (provider : K) (output : Slice U8) : Result Outcome := do
  let plan ← Mode10Preflight.expected payload
  match plan with
  | .Ok prepared =>
    let identification ← decimal_to_bcd payload.context.identification_number
    let supplied ← keys.get_key provider payload.context
    match supplied with
    | .Ok key => finish payload prepared identification key output
    | .Err error => ok (.Err error, output)
  | .Err error => ok (.Err error, output)

theorem public_exact {K : Type} (keys : KeyProvider K) (finish : Finish)
    (ccm_contract : Mode10Payload.proof_finish = finish)
    (payload : Mode10Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output = expected keys finish payload provider output := by
  unfold Mode10Payload.decrypt_into expected
  rw [Mode10Preflight.exact, ccm_contract]
  rfl

theorem preflight_error {K : Type} (keys : KeyProvider K) (payload : Mode10Payload)
    (provider : K) (output : Slice U8) (error : DecryptionError)
    (rejected : Mode10Preflight.expected payload = ok (.Err error)) :
    payload.decrypt_into keys provider output = ok (.Err error, output) := by
  rw [public_exact keys _ rfl, expected, rejected]
  simp [bind_ok]

theorem provider_error {K : Type} (keys : KeyProvider K) (payload : Mode10Payload)
    (provider : K) (output : Slice U8) (prepared : ProofMode10) (error : DecryptionError)
    (preflight : Mode10Preflight.expected payload = ok (.Ok prepared))
    (lookup : keys.get_key provider payload.context = ok (.Err error)) :
    payload.decrypt_into keys provider output = ok (.Err error, output) := by
  obtain ⟨digits, packed, _⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
  rw [public_exact keys _ rfl, expected, preflight]
  simp [packed, lookup, bind_ok]

#print axioms provider_error
#print axioms public_exact

end Mode10Worker
