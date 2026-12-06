import Mode10WorkerProof

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode10

namespace Mode10Output

abbrev Setup := Mode10Payload → ProofMode10 → Array U8 4#usize → Slice U8 →
  Result (core.result.Result ProofMode10Cipher DecryptionError)

abbrev Open := ProofMode10Cipher → Slice U8 → Result (Bool × Slice U8)

private def take (data : Slice U8) (width : Nat) : Slice U8 :=
  Slice.from (data.val.take width) (by simp)

private def zeros (data : Slice U8) : Slice U8 :=
  Slice.from (List.replicate data.val.length 0#u8) (by simp)

private def write (dest source : Slice U8) : Slice U8 :=
  Slice.from (dest.val.setSlice! 0 source.val) (by simp)

private theorem fill_exact (target : Slice U8) :
    core.slice.Slice.fill core.clone.CloneU8 target 0#u8 = ok (zeros target) := by
  have filled := core.slice.Slice.fill.spec core.clone.CloneU8 target 0#u8 (by simp [spec_ok])
  cases result : core.slice.Slice.fill core.clone.CloneU8 target 0#u8 using Result.cases
  · simp [result, spec_ok] at filled
    obtain ⟨_, bytes⟩ := filled
    congr
    apply Slice.ext
    simpa [zeros] using bytes
  · simp [result] at filled
  · simp [result] at filled

def expected (setup : Setup) (openCcm : Open) : Mode10Worker.Finish :=
  fun payload prepared identification key output => do
    let configured ← setup payload prepared identification key
    match configured with
    | .Err error => ok (.Err error, output)
    | .Ok cipher =>
      if prepared.payload_len.val > output.val.length then
        ok (.Err .InvalidDataLength, output)
      else if prepared.data.val.length ≠ prepared.payload_len.val ∨
          prepared.encrypted_len.val > prepared.data.val.length then
        fail .panic
      else
        let (authenticated, changed) ← openCcm cipher (take prepared.data prepared.encrypted_len.val)
        if authenticated then
          ok (.Ok prepared.payload_len, write output (write prepared.data changed))
        else ok (.Err .AuthenticationFailed, write output (zeros prepared.data))

set_option linter.unusedSimpArgs false in
theorem finish_exact (setup : Setup) (openCcm : Open)
    (setup_contract : Mode10Payload.proof_setup = setup)
    (ccm_contract : proof_ccm_open = openCcm) :
    Mode10Payload.proof_finish = expected setup openCcm := by
  funext payload prepared identification key output
  unfold Mode10Payload.proof_finish expected
  rw [setup_contract, ccm_contract]
  congr 1
  funext configured
  cases configured with
  | Err error => rfl
  | Ok cipher =>
    by_cases capacity : prepared.payload_len.val ≤ output.val.length
    · simp [capacity, Nat.not_lt_of_ge capacity, core.slice.Slice.get_mut,
        core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, List.slice]
      by_cases dataWidth : prepared.data.val.length = prepared.payload_len.val
      · by_cases encrypted : prepared.encrypted_len.val ≤ prepared.payload_len.val
        · simp [dataWidth, encrypted, Nat.not_lt_of_ge encrypted, core.slice.Slice.copy_from_slice,
            core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.Slice.index_mut,
            Slice.len, take, write, List.slice, Nat.min_eq_left capacity]
          congr 1
          funext opened
          obtain ⟨authenticated, changed⟩ := opened
          cases authenticated <;> simp [fill_exact, zeros, write, dataWidth]
        · simp [dataWidth, encrypted, Nat.lt_of_not_ge encrypted, core.slice.Slice.copy_from_slice,
            core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.Slice.index_mut,
            Slice.len, List.slice, Nat.min_eq_left capacity]
      · simp [dataWidth, Ne.symm dataWidth, core.slice.Slice.copy_from_slice,
          Slice.len, List.slice, Nat.min_eq_left capacity]
    · simp [capacity, Nat.lt_of_not_ge capacity, core.slice.Slice.get_mut,
        core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]

theorem public_exact {K : Type} (keys : KeyProvider K) (setup : Setup) (openCcm : Open)
    (setup_contract : Mode10Payload.proof_setup = setup) (ccm_contract : proof_ccm_open = openCcm)
    (payload : Mode10Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode10Worker.expected keys (expected setup openCcm) payload provider output :=
  Mode10Worker.public_exact keys _ (finish_exact setup openCcm setup_contract ccm_contract)
    payload provider output

theorem completed_bytes (setup : Setup) (openCcm : Open)
    (setup_contract : Mode10Payload.proof_setup = setup) (ccm_contract : proof_ccm_open = openCcm)
    (payload : Mode10Payload) (prepared : ProofMode10) (identification : Array U8 4#usize)
    (key output : Slice U8) (cipher : ProofMode10Cipher) (authenticated : Bool) (changed : Slice U8)
    (setup_ok : setup payload prepared identification key = ok (.Ok cipher))
    (ccm_result : openCcm cipher (take prepared.data prepared.encrypted_len.val) = ok (authenticated, changed))
    (capacity : prepared.payload_len.val ≤ output.val.length)
    (dataWidth : prepared.data.val.length = prepared.payload_len.val)
    (encrypted : prepared.encrypted_len.val ≤ prepared.data.val.length)
    (widthPreserved : changed.val.length = prepared.encrypted_len.val) :
    payload.proof_finish prepared identification key output ⦃ outcome =>
      outcome.1 = (if authenticated then .Ok prepared.payload_len else .Err .AuthenticationFailed) ∧
      outcome.2.val =
        (if authenticated then changed.val ++ prepared.data.val.drop prepared.encrypted_len.val
          else List.replicate prepared.payload_len.val 0#u8) ++ output.val.drop prepared.payload_len.val ⦄ := by
  rw [finish_exact setup openCcm setup_contract ccm_contract]
  have encryptedFits : prepared.encrypted_len.val ≤ prepared.payload_len.val := by omega
  have complete : changed.val.take prepared.encrypted_len.val = changed.val := by
    rw [← widthPreserved, List.take_length]
  have kept : changed.val.length + (prepared.data.val.length - prepared.encrypted_len.val) =
      prepared.payload_len.val := by omega
  have takeAll : (changed.val ++ prepared.data.val.drop prepared.encrypted_len.val).take
      prepared.payload_len.val = changed.val ++ prepared.data.val.drop prepared.encrypted_len.val := by
    apply List.take_of_length_le
    simp [kept]
  cases authenticated <;>
    simp [expected, setup_ok, ccm_result, capacity, dataWidth, spec_ok, write, zeros,
      List.setSlice!, Nat.not_lt_of_ge capacity, Nat.not_lt_of_ge encryptedFits, widthPreserved,
      Nat.min_eq_left encryptedFits, complete, takeAll]

theorem authentication_error_bytes (setup : Setup) (openCcm : Open)
    (setup_contract : Mode10Payload.proof_setup = setup) (ccm_contract : proof_ccm_open = openCcm)
    (payload : Mode10Payload) (prepared : ProofMode10) (identification : Array U8 4#usize)
    (key output : Slice U8) (cipher : ProofMode10Cipher) (changed : Slice U8)
    (setup_ok : setup payload prepared identification key = ok (.Ok cipher))
    (ccm_result : openCcm cipher (take prepared.data prepared.encrypted_len.val) = ok (false, changed))
    (capacity : prepared.payload_len.val ≤ output.val.length)
    (dataWidth : prepared.data.val.length = prepared.payload_len.val)
    (encrypted : prepared.encrypted_len.val ≤ prepared.data.val.length) :
    payload.proof_finish prepared identification key output ⦃ outcome =>
      outcome.1 = .Err .AuthenticationFailed ∧
      outcome.2.val = List.replicate prepared.payload_len.val 0#u8 ++ output.val.drop prepared.payload_len.val ⦄ := by
  rw [finish_exact setup openCcm setup_contract ccm_contract]
  have encryptedFits : prepared.encrypted_len.val ≤ prepared.payload_len.val := by omega
  simp [expected, setup_ok, ccm_result, capacity, dataWidth, spec_ok, write, zeros,
    List.setSlice!, Nat.not_lt_of_ge capacity, Nat.not_lt_of_ge encryptedFits]

theorem public_authentication_error_bytes {K : Type} (keys : KeyProvider K)
    (setup : Setup) (openCcm : Open)
    (setup_contract : Mode10Payload.proof_setup = setup) (ccm_contract : proof_ccm_open = openCcm)
    (payload : Mode10Payload) (provider : K) (output key : Slice U8) (prepared : ProofMode10)
    (identification : Array U8 4#usize) (cipher : ProofMode10Cipher) (changed : Slice U8)
    (preflight : Mode10Preflight.expected payload = ok (.Ok prepared))
    (packed : decimal_to_bcd payload.context.identification_number = ok identification)
    (lookup : keys.get_key provider payload.context = ok (.Ok key))
    (setup_ok : setup payload prepared identification key = ok (.Ok cipher))
    (ccm_result : openCcm cipher (take prepared.data prepared.encrypted_len.val) = ok (false, changed))
    (capacity : prepared.payload_len.val ≤ output.val.length)
    (dataWidth : prepared.data.val.length = prepared.payload_len.val)
    (encrypted : prepared.encrypted_len.val ≤ prepared.data.val.length) :
    payload.decrypt_into keys provider output ⦃ outcome =>
      outcome.1 = .Err .AuthenticationFailed ∧
      outcome.2.val = List.replicate prepared.payload_len.val 0#u8 ++ output.val.drop prepared.payload_len.val ⦄ := by
  rw [Mode10Worker.public_exact keys _ rfl]
  simpa [Mode10Worker.expected, preflight, packed, lookup, bind_ok] using
    authentication_error_bytes setup openCcm setup_contract ccm_contract payload prepared identification
    key output cipher changed setup_ok ccm_result capacity dataWidth encrypted

#print axioms public_authentication_error_bytes

#print axioms authentication_error_bytes
#print axioms completed_bytes
#print axioms finish_exact
#print axioms public_exact

end Mode10Output
