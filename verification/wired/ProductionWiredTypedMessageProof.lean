import ProductionWiredMessageExactProof
import ProductionTypedMessageProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message
open m_bus_core mbus_data wired_mbus_link_layer ProductionWiredRoot ProductionWiredMessageExact ProductionTypedMessage

namespace ProductionWiredTypedMessage

theorem direct_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (ordinary : ci ≠ 0x90#u8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci :: tail ∧
      ∀ information protocol width transport,
        Supported protocol →
        ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) →
        protocolRoute information = some (protocol, width) →
        ProductionMessageTransport.header (widen width) (body.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ body.val.length →
        ProductionMessageTransport.protection transport = false →
        ∃ decoded, predicted protocol (body.drop (start width)) decoded ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (packet body ci protocol width transport decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.direct_from_wire wire strict control ci function address tail ordinary link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro information protocol width transport supported selected route header fits clear
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ := ran information selected (by simp [route])
  rw [route] at row
  cases row
  obtain ⟨decoded, checked, bodyResult⟩ := clear_body body ci protocol width transport supported header fits clear
  exact ⟨decoded, checked, by simpa [bodyResult] using exactResult⟩

theorem nested_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci content information protocol width transport,
        let input := ProductionAflNested.transportSlice fields.transport
        Supported protocol →
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: content →
        ProductionApplicationEntry.controlOutcome input ci = ok (.Ok information) →
        protocolRoute information = some (protocol, width) →
        ProductionMessageTransport.header (widen width) (input.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ input.val.length →
        ProductionMessageTransport.protection transport = false →
        ∃ decoded, predicted protocol (input.drop (start width)) decoded ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
            (authenticated body (packet input ci protocol width transport decoded))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci content information protocol width transport
  dsimp only
  intro supported accepted nested selected route decodedHeader fits clear
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ :=
    ran header ci content information accepted nested selected (by simp [route])
  rw [route] at row
  cases row
  obtain ⟨decoded, checked, bodyResult⟩ :=
    clear_body (ProductionAflNested.transportSlice header.transport) ci protocol width transport supported decodedHeader fits clear
  exact ⟨decoded, checked, by simpa [bodyResult] using exactResult⟩

#print axioms direct_from_wire
#print axioms nested_from_wire

end ProductionWiredTypedMessage
