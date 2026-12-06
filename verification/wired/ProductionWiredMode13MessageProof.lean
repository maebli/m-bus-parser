import ProductionWiredMode13Proof
import ProductionWiredMessageExactProof
import ProductionWireControlProof

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer application_message m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot ProductionWiredMessageExact ProductionWiredMode13
open m_bus_core.decryption.mode13

namespace ProductionWiredMode13Message

theorem handshake_control (body : Slice U8) (ci : U8)
    (wire : ci = 0x5F#u8 ∨ ci = 0x9E#u8 ∨ ci = 0x9F#u8) :
    ∃ information width, ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) ∧
      protocolRoute information = some (.TlsHandshake, width) ∧
      width.val = if ci = 0x9E#u8 then 4 else 12 := by
  rw [ProductionWireControl.control_at_body]
  rcases wire with rfl | rfl | rfl <;>
    simp [ProductionWireControl.outcome, ProductionWireControl.bodyChoice, ProductionWireControl.selected, protocolRoute]

#print axioms handshake_control

def headerOf : TransportHeader → Option ShortTplHeader
  | .None => none
  | .Short header => some header
  | .Long header => some header.short_tpl_header

private theorem protectedTransport (transport : TransportHeader) (header : ShortTplHeader)
    (transportHeader : headerOf transport = some header)
    (mode : ProductionMode13Access.isMode13 header.configuration_field) :
    ProductionMessageTransport.protection transport = true := by
  cases transport <;> simp [headerOf] at transportHeader
  all_goals
    subst header
    unfold ProductionMode13Access.isMode13 at mode
    simp [ProductionMessageTransport.protection, RootRecordSelection.encrypted,
      mode]

private theorem packet_run (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (packet : Packet) (envelope : ApplicationMessage) (header : ShortTplHeader)
    (application : packet.user_data = some (.ApplicationMessage envelope))
    (hasHeader : headerOf envelope.transport_header = some header)
    (mode : ProductionMode13Access.isMode13 header.configuration_field)
    (session : TlsSession) (output : Slice U8) :
    decryptPacket packet session output = staged aes (selected header envelope.payload) session output := by
  simp only [decryptPacket, application]
  rw [ProductionMode13PublicChain.exact aes contract]
  have transportExact : ProductionMode13Access.transport (.ApplicationMessage envelope) =
      some (header, envelope.payload) := by
    cases current : envelope.transport_header <;>
      simp [ProductionMode13Access.transport, current, headerOf] at hasHeader ⊢
    all_goals subst header; rfl
  simp [staged, selected, ProductionMode13Access.publicOutcome, transportExact, mode]
  rfl

theorem direct_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (tail : List U8) (ordinary : ci ≠ 0x90#u8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = ci :: tail ∧
      ∀ information width transport header,
        ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) →
        protocolRoute information = some (.TlsHandshake, width) →
        ProductionMessageTransport.header (widen width) (body.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ body.val.length →
        headerOf transport = some header →
        ProductionMode13Access.isMode13 header.configuration_field →
        ∃ packet, parse strict wire = ok (.Ok packet) ∧
          ∀ session output, decryptPacket packet session output =
            staged aes (selected header (body.drop (start width))) session output := by
  obtain ⟨frame, body, _, hasBody, bytes, parsed⟩ :=
    ProductionWiredMessageExact.direct_from_wire wire strict control ci function address tail ordinary link
  refine ⟨frame, body, hasBody, bytes, ?_⟩
  intro information width transport header selectedControl routed decoded fits hasHeader mode
  obtain ⟨protocol, size, row, run⟩ := parsed information selectedControl (by simp [routed])
  rw [routed] at row
  cases row
  let envelope : ApplicationMessage := ⟨ci, .TlsHandshake, transport, none, none, body.drop (start width)⟩
  let block := UserDataBlock.ApplicationMessage envelope
  let packet : Packet := ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩
  have protectedHeader := protectedTransport transport header hasHeader mode
  refine ⟨packet, ?_, ?_⟩
  · simpa [message, messageWith, decoded, fits, protectedHeader, wrap, bind_ok, envelope, block,
      packet, ProductionWiredPayload.packetResult] using run
  · exact packet_run aes contract packet envelope header rfl hasHeader mode

theorem nested_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control : U8) (function : m_bus_core.Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci rest information width transport header,
        let input := ProductionAflNested.transportSlice fields.transport
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: rest →
        ProductionApplicationEntry.controlOutcome input ci = ok (.Ok information) →
        protocolRoute information = some (.TlsHandshake, width) →
        ProductionMessageTransport.header (widen width) (input.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ input.val.length →
        headerOf transport = some header →
        ProductionMode13Access.isMode13 header.configuration_field →
        ∃ packet, parse strict wire = ok (.Ok packet) ∧
          ∀ session output, decryptPacket packet session output =
            staged aes (selected header (input.drop (start width))) session output := by
  obtain ⟨frame, body, _, hasBody, bytes, parsed⟩ :=
    ProductionWiredMessageExact.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, hasBody, bytes, ?_⟩
  intro fields ci rest information width transport header
  dsimp only
  intro accepted content selectedControl routed decoded fits hasHeader mode
  obtain ⟨protocol, size, row, run⟩ := parsed fields ci rest information accepted content selectedControl
    (by simp [routed])
  rw [routed] at row
  cases row
  let input := ProductionAflNested.transportSlice fields.transport
  let envelope : ApplicationMessage := ⟨ci, .TlsHandshake, transport, none, some body, input.drop (start width)⟩
  let block := UserDataBlock.ApplicationMessage envelope
  let packet : Packet := ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩
  have protectedHeader := protectedTransport transport header hasHeader mode
  have chosen : ProductionAflFinish.selectedHeader transport = some header := hasHeader
  have allowed : ProductionAflFinish.modeAllowed header := Or.inr (Or.inr mode)
  refine ⟨packet, ?_, packet_run aes contract packet envelope header rfl hasHeader mode⟩
  simpa [input, message, messageWith, decoded, fits, protectedHeader, wrap, bind_ok, envelope, block,
    packet, authenticated, ProductionAflFinish.attach, chosen, allowed, ProductionWiredPayload.packetResult] using run

#print axioms nested_from_wire
#print axioms direct_from_wire

end ProductionWiredMode13Message
