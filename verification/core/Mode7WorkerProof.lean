import ProductionMode7

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7Worker

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8
abbrev Prepare := Mode7Payload → Result (core.result.Result (Slice U8 × Usize) DecryptionError)
abbrev VerifyMac := authentication.AuthenticationHeader → Slice U8 → U32 → Bool →
  Result (core.result.Result Unit DecryptionError)
abbrev Finish := Mode7Payload → Slice U8 → Slice U8 → Usize → Slice U8 → Result Outcome

private def slicePrefix (output : Slice U8) (size : Nat) : Slice U8 :=
  Slice.from (output.val.take size) (by simp)

private def writeback (output : Slice U8) (body : Slice U8) (width : Nat) : Slice U8 :=
  if body.val.length = width then Slice.from (output.val.setSlice! 0 body.val) (by simp)
  else output

private def wiped (dest : Slice U8) : Slice U8 :=
  Slice.from (List.replicate dest.val.length 0#u8) (by simp)

private theorem fill_exact (target : Slice U8) :
    core.slice.Slice.fill core.clone.CloneU8 target 0#u8 = ok (wiped target) := by
  have filled := core.slice.Slice.fill.spec core.clone.CloneU8 target 0#u8 (by simp [spec_ok])
  cases result : core.slice.Slice.fill core.clone.CloneU8 target 0#u8 using Result.cases
  · simp [result, spec_ok] at filled
    obtain ⟨_, bytes⟩ := filled
    congr
    apply Slice.ext
    simpa [wiped] using bytes
  · simp [result] at filled
  · simp [result] at filled

def expected {K : Type} (keys : KeyProvider K) (prepare : Prepare) (verify : VerifyMac) (finish : Finish)
    (payload : Mode7Payload) (provider : K) (output : Slice U8) : Result Outcome := do
  let prepared ← prepare payload
  match prepared with
  | .Err error => ok (.Err error, output)
  | .Ok (data, encrypted) =>
    if data.val.length ≤ output.val.length then
      let target := slicePrefix output data.val.length
      let supplied ← keys.get_key provider payload.context
      match supplied with
      | .Err error => ok (.Err error, output)
      | .Ok key =>
        let checked ← verify payload.authentication key payload.context.identification_number payload.from_meter
        match checked with
        | .Err error => ok (.Err error, writeback output (wiped target) data.val.length)
        | .Ok _ =>
          if encrypted = 0#usize then
            if payload.configuration.raw.val &&& 8 ≠ 0 then
              ok (.Err .UnsupportedConfiguration, output)
            else ok (.Ok data.len, writeback output data data.val.length)
          else
            let (result, changed) ← finish payload key data encrypted target
            ok (result, writeback output changed data.val.length)
    else ok (.Err .InvalidDataLength, output)

set_option linter.unusedSimpArgs false in
theorem public_exact {K : Type} (keys : KeyProvider K)
    (prepare : Prepare) (verify : VerifyMac) (finish : Finish)
    (prepare_contract : Mode7Payload.proof_prepare = prepare)
    (mac_contract : afl.verify_afl_cmac = verify)
    (decrypt_contract : Mode7Payload.proof_finish_encrypted = finish)
    (payload : Mode7Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output = expected keys prepare verify finish payload provider output := by
  unfold Mode7Payload.decrypt_into expected
  rw [prepare_contract, mac_contract, decrypt_contract]
  congr 1
  funext prepared
  cases prepared with
  | Err error => rfl
  | Ok plan =>
    obtain ⟨data, encrypted⟩ := plan
    by_cases capacity : data.val.length ≤ output.val.length
    · have unchanged : Slice.from (output.val.setSlice! 0 (output.val.take data.val.length)) (by simp) =
          output := by
        apply Slice.ext
        simp [List.setSlice!, Nat.min_eq_left capacity, List.take_take]
      simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
        List.slice, capacity, slicePrefix, writeback, unchanged]
      congr 1
      funext provided
      cases provided with
      | Err error => rfl
      | Ok key =>
        simp only
        congr 1
        funext mac
        cases mac <;> simp [fill_exact, slicePrefix, wiped, Nat.min_eq_left capacity]
        by_cases empty : encrypted = 0#usize <;>
          simp [empty, ConfigurationField.impl.raw, lift, core.slice.Slice.copy_from_slice,
            Slice.len, Slice.length, Nat.min_eq_left capacity, List.setSlice!, List.take_append_drop, List.take_take]
    · simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, capacity]

theorem mac_error_bytes {K : Type} (keys : KeyProvider K)
    (prepare : Prepare) (verify : VerifyMac)
    (prepare_contract : Mode7Payload.proof_prepare = prepare)
    (mac_contract : afl.verify_afl_cmac = verify)
    (payload : Mode7Payload) (provider : K) (output data key : Slice U8)
    (encrypted : Usize) (error : DecryptionError)
    (prepared : prepare payload = ok (.Ok (data, encrypted)))
    (capacity : data.val.length ≤ output.val.length)
    (lookup : keys.get_key provider payload.context = ok (.Ok key))
    (rejected : verify payload.authentication key payload.context.identification_number payload.from_meter =
      ok (.Err error)) :
    payload.decrypt_into keys provider output ⦃ outcome =>
      outcome.1 = .Err error ∧ outcome.2.val =
        List.replicate data.val.length 0#u8 ++ output.val.drop data.val.length ⦄ := by
  rw [public_exact keys prepare verify _ prepare_contract mac_contract rfl]
  simp [expected, prepared, capacity, lookup, rejected, spec_ok, bind_ok, writeback, wiped,
    slicePrefix, List.setSlice!]

#print axioms mac_error_bytes

#print axioms public_exact

end Mode7Worker
