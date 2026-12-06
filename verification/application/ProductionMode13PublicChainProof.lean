import ProductionMode13AccessProof
import ProductionTlsDecryptCompositionProof

open Aeneas Aeneas.Std Result m_bus_application_layer
open m_bus_application_layer.m_bus_core.decryption.mode13

namespace ProductionMode13PublicChain

abbrev Outcome := core.result.Result (Option Usize) Mode13Error × Slice U8

def finish (run : Mode13Payload → Result ProductionTlsPreflight.Decrypted)
    (selected : core.result.Result (Option Mode13Payload) Mode13Error) (output : Slice U8) : Result Outcome :=
  match selected with
  | .Err error => ok (.Err error, output)
  | .Ok none => ok (.Ok none, output)
  | .Ok (some payload) => do
    let (decrypted, written) ← run payload
    match decrypted with
    | .Err error => ok (.Err error, written)
    | .Ok bytes => ok (.Ok (some bytes), written)

theorem exact (aesGcmOpen : TlsPrimitive.AesGcmOpen)
    (contract : ∀ session nonce aad tag dest,
      proof_open_aes_gcm session nonce aad tag dest =
        aesGcmOpen session nonce.val aad.val tag.val dest.val)
    (block : UserDataBlock) (session : TlsSession) (output : Slice U8) :
    (do
      let selected ← block.mode13_payload
      finish (fun payload => payload.decrypt_into session output) selected output) =
      finish (fun payload => ProductionTlsPreflight.expected
        (ProductionTlsDecryptComposition.afterPreflight
          (ProductionTlsDecryptComposition.aesGcmRecordCipher aesGcmOpen)) payload session output)
        (ProductionMode13Access.publicOutcome block) output := by
  rw [ProductionMode13Access.public_exact, bind_ok]
  have decipher : (fun payload : Mode13Payload => payload.decrypt_into session output) =
      fun payload => ProductionTlsPreflight.expected
        (ProductionTlsDecryptComposition.afterPreflight
          (ProductionTlsDecryptComposition.aesGcmRecordCipher aesGcmOpen)) payload session output := by
    funext payload
    exact ProductionTlsDecryptComposition.public_aes_gcm_exact aesGcmOpen contract payload session output
  rw [decipher]

theorem missing_or_rejected (block : UserDataBlock) (session : TlsSession) (output : Slice U8)
    (selected : core.result.Result Unit Mode13Error)
    (rejected : ProductionMode13Access.publicOutcome block =
      match selected with
      | .Ok _ => .Ok none
      | .Err error => .Err error) :
    (do
      let state ← block.mode13_payload
      finish (fun payload => payload.decrypt_into session output) state output) =
      match selected with
      | .Ok _ => ok (.Ok none, output)
      | .Err error => ok (.Err error, output) := by
  cases selected <;> simp [ProductionMode13Access.public_exact, rejected, finish]

theorem invalid_session_key (payload : Mode13Payload) (session : TlsSession) (output : Slice U8)
    (length : session.key.val.length ≠ ProductionTlsPreflight.requiredKeyBytes session.cipher_suite) :
    payload.decrypt_into session output = ok (.Err .InvalidKeyLength, output) := by
  rw [ProductionTlsPreflight.public_exact _ rfl]
  simp [ProductionTlsPreflight.expected, length]

theorem record_rejection {decryptRecords : Mode13Payload → TlsSession → Slice U8 → Usize →
      Result ProductionTlsPreflight.Decrypted}
    (contract : Mode13Payload.proof_decrypt_records = decryptRecords)
    (payload : Mode13Payload) (session : TlsSession) (output : Slice U8)
    (total : Usize) (count offset nextSequence : U64)
    (key : session.key.val.length = ProductionTlsPreflight.requiredKeyBytes session.cipher_suite)
    (measured : ProductionTlsPreflight.measure payload.records.val 0#usize 0#u64 = .Ok (total, count))
    (offset_ok : count - 1#u64 = ok offset)
    (sequence_ok : U64.checked_add session.sequence_number offset = some nextSequence)
    (fits : total.val ≤ output.val.length)
    (error : Mode13Error) (changed : Slice U8)
    (returned : decryptRecords payload session (Slice.from (output.val.take total.val) (by simp)) total =
      ok (.Err error, changed))
    (width : changed.val.length = total.val) :
    ∃ bytes, payload.decrypt_into session output = ok (.Err error, bytes) ∧
      bytes.val = List.replicate total.val 0#u8 ++ output.val.drop total.val := by
  have exactOutput := ProductionTlsPreflight.writeback_exact decryptRecords contract payload session output
    total count offset nextSequence key measured offset_ok sequence_ok fits (.Err error) changed returned width
  exact ⟨_, exactOutput, by simp⟩

#print axioms record_rejection
#print axioms exact
#print axioms missing_or_rejected
#print axioms invalid_session_key

end ProductionMode13PublicChain
