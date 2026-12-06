import ProductionMode7

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7CipherRoute

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8
abbrev Derive := Slice U8 → U8 → U32 → U32 → Result (core.result.Result (Array U8 16#usize) DecryptionError)
abbrev Cbc := Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Outcome
abbrev Unpack := Mode7Payload → Usize → Usize → Slice U8 → Result Outcome

private def take (data : Slice U8) (width : Nat) : Slice U8 :=
  Slice.from (data.val.take width) (by simp)

private def write (dest source : Slice U8) : Slice U8 :=
  Slice.from (dest.val.setSlice! 0 source.val) (by simp)

def expected (derive : Derive) (cbc : Cbc) (unpack : Unpack)
    (payload : Mode7Payload) (key data : Slice U8) (encrypted : Usize) (target : Slice U8) :
    Result Outcome := do
  let derived ← derive key (if payload.from_meter then 0#u8 else 16#u8)
    payload.authentication.message_counter payload.context.identification_number
  match derived with
  | .Err error => ok (.Err error, target)
  | .Ok secret =>
    if target.val.length ≠ data.val.length ∨ encrypted.val > data.val.length then fail .panic
    else
      let ciphertext := take data encrypted.val
      let (result, changed) ← cbc ciphertext secret.to_slice (Array.repeat 16#usize 0#u8).to_slice ciphertext
      let destination := write data changed
      match result with
      | .Err error => ok (.Err error, destination)
      | .Ok _ => unpack payload data.len encrypted destination

set_option linter.unusedSimpArgs false in
theorem exact (derive : Derive) (cbc : Cbc) (unpack : Unpack)
    (derive_contract : afl.ephemeral_key = derive) (cbc_contract : decrypt_aes_cbc_into = cbc)
    (unpack_contract : Mode7Payload.proof_finish_plain = unpack) :
    Mode7Payload.proof_finish_encrypted = expected derive cbc unpack := by
  funext payload key data encrypted target
  unfold Mode7Payload.proof_finish_encrypted expected
  rw [derive_contract, cbc_contract, unpack_contract]
  cases h : payload.from_meter <;> simp [h, bind_ok]
  all_goals
    congr 1
    funext secret
    cases secret with
    | Err error => rfl
    | Ok secret =>
      by_cases width : target.val.length = data.val.length
      · by_cases fit : encrypted.val ≤ data.val.length
        · simp [width, fit, Nat.not_lt_of_ge fit, core.slice.Slice.copy_from_slice,
            core.slice.index.SliceIndexRangeToUsizeSlice.index,
            core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
            core.slice.index.Slice.index_mut, Slice.len, lift, take, write, List.slice]
          congr 1
          funext encryptedResult
          obtain ⟨result, changed⟩ := encryptedResult
          cases result <;> rfl
        · simp [width, fit, Nat.lt_of_not_ge fit, core.slice.Slice.copy_from_slice,
            core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.len]
      · simp [width, core.slice.Slice.copy_from_slice, Slice.len]

#print axioms exact

end Mode7CipherRoute
