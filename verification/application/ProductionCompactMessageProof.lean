import ProductionCompactHeaderInMessageProof
import ProductionMessageProof
import ProductionMessagePublicProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core

namespace ProductionCompactMessage

def agrees (wire : List U8) : core.result.Result ApplicationPayload ApplicationLayerError → Prop
  | .Ok (.Compact frame) => ProductionCompactHeaderProof.agrees wire (.Ok frame)
  | .Err error => ProductionCompactHeaderProof.agrees wire (.Err error)
  | _ => False

theorem compact_exact (payload : Slice U8) :
    ApplicationMessage.proof_compact_payload payload ⦃ agrees payload.val ⦄ := by
  unfold ApplicationMessage.proof_compact_payload
  apply spec_bind (ProductionCompactHeaderProof.parse_correct payload)
  intro decoded checked
  cases decoded <;> simpa [agrees, spec_ok] using checked

theorem public_decode_payload (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false)
    (protocol : message.protocol = .Compact) :
    message.decode_payload payload ⦃ agrees payload.val ⦄ := by
  simpa [ApplicationMessage.decode_payload, ProductionMessage.no_verification message clear,
    protocol, ApplicationMessage.proof_message_payload] using compact_exact payload

theorem public_decode (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false)
    (protocol : message.protocol = .Compact) :
    message.decode ⦃ agrees message.payload.val ⦄ := by
  simpa [ApplicationMessage.decode, clear] using public_decode_payload message message.payload clear protocol

noncomputable def rawOutcome (payload : Slice U8) :
    Result (core.result.Result UserDataBlock ApplicationLayerError) := do
  let descriptors := payload.drop 1#usize
  let parsed ← compact.CompactFrame.parse descriptors
  match parsed with
  | .Err error => ok (.Err error)
  | .Ok _ => ok (.Ok (.ApplicationMessage ⟨0x79#u8, .Compact, .None, none, none, descriptors⟩))

theorem message_from_wire (payload : Slice U8) (strict : Bool)
    (head : payload.val.head? = some 0x79#u8) :
    (if strict then parse_application_layer_strict_afl payload else parse_application_layer payload) =
      rawOutcome payload := by
  rw [ProductionMessage.validated_frame_from_wire payload strict 0x79#u8 .Compact head (Or.inr ⟨rfl, rfl⟩)]
  simp [ProductionMessage.validatedFrame, ApplicationMessage.proof_message_payload,
    ApplicationMessage.proof_compact_payload, rawOutcome]
  congr 1
  funext parsed
  cases parsed <;> simp

#print axioms message_from_wire
#print axioms public_decode
#print axioms public_decode_payload
#print axioms compact_exact

end ProductionCompactMessage
