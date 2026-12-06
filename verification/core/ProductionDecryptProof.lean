import ProductionDecrypt

open Aeneas Aeneas.Std Result m_bus_core m_bus_core.decryption

namespace ProductionDecrypt

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8

def expected {K : Type} (keys : KeyProvider K) (provider : K)
    (iv : EncryptedPayload → Result (Array U8 16#usize))
    (cipher : Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Outcome)
    (payload : EncryptedPayload) (output : Slice U8) : Result Outcome := do
  let supplied ← keys.get_key provider payload.context
  match supplied with
  | .Err error => ok (.Err error, output)
  | .Ok key =>
    match payload.context.security_mode with
    | .NoEncryption =>
      if payload.data.val.length ≤ output.val.length then
        ok (.Ok payload.data.len, Slice.from
          (List.setSlice! output.val 0 payload.data.val) (by simp))
      else ok (.Err .InvalidDataLength, output)
    | .AesCbc128IvZero => cipher payload.data key (Array.repeat 16#usize 0#u8).to_slice output
    | .AesCbc128IvNonZero => do
      let vector ← iv payload
      cipher payload.data key vector.to_slice output
    | mode => ok (.Err (.UnsupportedMode mode), output)

set_option linter.unusedSimpArgs false in
theorem public_exact {K : Type} (keys : KeyProvider K) (provider : K)
    (iv : EncryptedPayload → Result (Array U8 16#usize))
    (cipher : Slice U8 → Slice U8 → Slice U8 → Slice U8 → Result Outcome)
    (iv_contract : EncryptedPayload._derive_iv = iv)
    (cipher_contract : decrypt_aes_cbc_into = cipher)
    (payload : EncryptedPayload) (output : Slice U8) :
    EncryptedPayload.decrypt_into keys payload provider output =
      expected keys provider iv cipher payload output := by
  unfold EncryptedPayload.decrypt_into expected
  rw [iv_contract, cipher_contract]
  congr 1
  funext supplied
  cases supplied with
  | Err error => rfl
  | Ok key =>
    cases mode : payload.context.security_mode <;> simp [mode, lift]
    by_cases fit : payload.data.val.length ≤ output.val.length <;>
      simp [fit, Slice.length, Slice.len, core.slice.Slice.get_mut, core.slice.Slice.copy_from_slice,
        core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]

#print axioms public_exact

end ProductionDecrypt
