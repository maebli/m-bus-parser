import ProductionSitpProof
import ProductionMessageProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message

namespace ProductionSitp

private theorem decoder (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false)
    (protocol : message.protocol = .SecurityTransfer) :
    message.decode_payload payload = parse_sitp payload := by
  simp [ApplicationMessage.decode_payload, ProductionMessage.no_verification message clear,
    protocol, ApplicationMessage.proof_message_payload]

theorem public_decode_payload (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false)
    (protocol : message.protocol = .SecurityTransfer) :
    message.decode_payload payload ⦃ returned => messageOf returned = some (expectedMessage payload.val) ⦄ := by
  rw [decoder message payload clear protocol]
  exact parse_correct payload

theorem public_decode (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false)
    (protocol : message.protocol = .SecurityTransfer) :
    message.decode ⦃ returned => messageOf returned = some (expectedMessage message.payload.val) ⦄ := by
  simpa [ApplicationMessage.decode, clear] using public_decode_payload message message.payload clear protocol

#print axioms public_decode
#print axioms public_decode_payload

end ProductionSitp
