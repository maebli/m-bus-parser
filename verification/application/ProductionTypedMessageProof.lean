import ProductionWiredMessageExactProof
import WiredSitpProof
import WiredCompactHeaderProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message
open m_bus_core ProductionWiredMessageExact

namespace ProductionTypedMessage

def predicted (protocol : ApplicationProtocol) (content : Slice U8) (decoded : Parsed ApplicationPayload) : Prop :=
  match protocol with
  | .SecurityTransfer => ProductionSitp.messageOf decoded = some (ProductionSitp.expectedMessage content.val)
  | .Compact =>
    match decoded with
    | .Ok (.Compact frame) => ProductionCompactHeaderProof.agrees content.val (.Ok frame)
    | .Err error => ProductionCompactHeaderProof.agrees content.val (.Err error)
    | _ => False
  | _ => decoded = ProductionMessage.commonPayload protocol content

def External (protocol : ApplicationProtocol) : Prop :=
  match protocol with
  | .DlmsCosem | .Sml | .ApplicationResetOrSelect | .ImageTransfer | .TlsHandshake => True
  | _ => False

def Supported (protocol : ApplicationProtocol) : Prop :=
  protocol = .SecurityTransfer ∨ protocol = .Compact ∨ ProductionMessage.Common protocol ∨ External protocol

theorem supported_exact (protocol : ApplicationProtocol) :
    Supported protocol ↔ protocol ≠ .ClockSet ∧ protocol ≠ .ClockAdjust ∧ protocol ≠ .Format := by
  cases protocol <;> simp [Supported, ProductionMessage.Common, External]

theorem payload_exact (protocol : ApplicationProtocol) (content : Slice U8)
    (supported : Supported protocol) :
    ApplicationMessage.proof_message_payload protocol content ⦃ predicted protocol content ⦄ := by
  rcases supported with rfl | rfl | common | external
  · exact ProductionSitp.parse_correct content
  · unfold ApplicationMessage.proof_message_payload ApplicationMessage.proof_compact_payload
    apply spec_bind (ProductionCompactHeaderProof.parse_correct content)
    intro decoded checked
    cases decoded <;> simpa [predicted, spec_ok] using checked
  · have first : ProductionMessage.FirstLaw := fun _ => rfl
    rw [ProductionMessage.common_payload first _ _ common, spec_ok]
    cases protocol <;> simp_all [ProductionMessage.Common, predicted]
  · cases protocol <;> simp_all [External, predicted, ProductionMessage.commonPayload,
      ApplicationMessage.proof_message_payload, spec_ok]

theorem decode_payload_exact (envelope : ApplicationMessage) (content : Slice U8)
    (clear : envelope.transport_header.is_encrypted = ok false) (supported : Supported envelope.protocol) :
    envelope.decode_payload content ⦃ predicted envelope.protocol content ⦄ := by
  simpa [ApplicationMessage.decode_payload, ProductionMessage.no_verification envelope clear]
    using payload_exact envelope.protocol content supported

theorem decode_exact (envelope : ApplicationMessage)
    (clear : envelope.transport_header.is_encrypted = ok false) (supported : Supported envelope.protocol) :
    envelope.decode ⦃ predicted envelope.protocol envelope.payload ⦄ := by
  simpa [ApplicationMessage.decode, clear] using decode_payload_exact envelope envelope.payload clear supported

def packet (data : Slice U8) (ci : U8) (protocol : ApplicationProtocol) (width : U8)
    (transport : TransportHeader) (decoded : Parsed ApplicationPayload) : Parsed UserDataBlock :=
  match decoded with
  | .Err error => .Err error
  | .Ok _ => wrap ⟨ci, protocol, transport, none, none, data.drop (start width)⟩

theorem clear_body (data : Slice U8) (ci : U8) (protocol : ApplicationProtocol) (width : U8)
    (transport : TransportHeader) (supported : Supported protocol)
    (header : ProductionMessageTransport.header (widen width) (data.drop 1#usize) ci = ok (.Ok transport))
    (fits : (start width).val ≤ data.val.length)
    (clear : ProductionMessageTransport.protection transport = false) :
    ∃ decoded, predicted protocol (data.drop (start width)) decoded ∧
      message data ci protocol width = ok (packet data ci protocol width transport decoded) := by
  have checked := payload_exact protocol (data.drop (start width)) supported
  generalize run : ApplicationMessage.proof_message_payload protocol (data.drop (start width)) = outcome at checked
  cases outcome using Result.cases with
  | div => simp at checked
  | vis error resume => simp at checked
  | ret result =>
    refine ⟨result, (spec_ok _).mp checked, ?_⟩
    unfold message messageWith
    cases result <;> simp [header, fits, clear, run, packet]

#print axioms decode_exact
#print axioms clear_body

end ProductionTypedMessage
