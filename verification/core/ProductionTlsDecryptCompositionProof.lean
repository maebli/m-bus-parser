import ProductionTlsPreflightProof
import ProductionTlsRecordCipherProof
import TlsPrimitiveProof

open Aeneas Aeneas.Std Result m_bus_core.decryption.mode13

namespace ProductionTlsDecryptComposition

abbrev RecordCipher :=
  ProductionTlsRecord.RecordBytes → TlsSession → U64 → Slice U8 →
    Result ProductionTlsRecordCipher.CipherResult

def afterPreflight (cipher : RecordCipher) (payload : Mode13Payload)
    (tls : TlsSession) (target : Slice U8) (total : Usize) :
    Result ProductionTlsPreflight.Decrypted :=
  ProductionTlsRecordCipher.expected cipher payload.records.val tls target total 0#usize 0#usize

private theorem iteration_exact (cipher : RecordCipher)
    (cipher_contract : ∀ record rest tls sequence dest,
      decrypt_record record tls sequence dest =
        cipher (ProductionTlsRecordCipher.recordBytes record rest) tls sequence dest) :
    Mode13Payload.proof_decrypt_records = afterPreflight cipher := by
  funext payload tls target total
  exact ProductionTlsRecordCipher.exact cipher cipher_contract payload.records tls target total
    0#usize 0#usize

theorem public_exact (cipher : RecordCipher)
    (cipher_contract : ∀ record rest tls sequence dest,
      decrypt_record record tls sequence dest =
        cipher (ProductionTlsRecordCipher.recordBytes record rest) tls sequence dest)
    (payload : Mode13Payload) (tls : TlsSession) (output : Slice U8) :
    payload.decrypt_into tls output =
      ProductionTlsPreflight.expected (afterPreflight cipher) payload tls output :=
  ProductionTlsPreflight.public_exact _ (iteration_exact cipher cipher_contract) payload tls output

def aesGcmRecordCipher (aesGcmOpen : TlsPrimitive.AesGcmOpen) : RecordCipher :=
  fun record tls sequence target => TlsPrimitive.expected aesGcmOpen record.payload tls sequence target

theorem public_aes_gcm_exact (aesGcmOpen : TlsPrimitive.AesGcmOpen)
    (cipher_contract : ∀ session nonce aad tag dest,
      proof_open_aes_gcm session nonce aad tag dest =
        aesGcmOpen session nonce.val aad.val tag.val dest.val)
    (payload : Mode13Payload) (tls : TlsSession) (output : Slice U8) :
    payload.decrypt_into tls output =
      ProductionTlsPreflight.expected (afterPreflight (aesGcmRecordCipher aesGcmOpen)) payload tls output := by
  apply public_exact
  intro record rest session sequence dest
  exact TlsPrimitive.exact aesGcmOpen cipher_contract record session sequence dest

#print axioms public_aes_gcm_exact
#print axioms public_exact

end ProductionTlsDecryptComposition
