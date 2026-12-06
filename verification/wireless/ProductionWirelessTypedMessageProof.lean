import ProductionWirelessMessageExactProof
import WirelessTypedMessageProof

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core
open m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessWireApplication ProductionWirelessDispatch ProductionWirelessMessageExact
open ProductionTypedMessage

namespace ProductionWirelessTypedMessage

theorem direct (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (information : ControlInformation) (protocol : application_message.ApplicationProtocol) (width : U8)
    (transport : application_message.TransportHeader)
    (bytes : body.val = ci :: tail) (ordinary : ci ≠ 0x90#u8)
    (selected : ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information))
    (routed : protocolRoute information = some (protocol, width))
    (supported : Supported protocol)
    (header : ProductionMessageTransport.header (widen width) (body.drop 1#usize) ci = ok (.Ok transport))
    (fits : (start width).val ≤ body.val.length) (clear : ProductionMessageTransport.protection transport = false) :
    ∃ decoded, predicted protocol (body.drop (start width)) decoded ∧
      ProductionWirelessMessageExact.Route body strict (ok (packet body ci protocol width transport decoded)) := by
  obtain ⟨decoded, typed, returned⟩ := clear_body body ci protocol width transport supported header fits clear
  exact ⟨decoded, typed, returned ▸ .direct bytes ordinary selected routed⟩

theorem nested (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (information : ControlInformation) (protocol : application_message.ApplicationProtocol) (width : U8)
    (fields : AflHeaderProof.HeaderFields) (transport : application_message.TransportHeader)
    (head : body.val.head? = some 0x90#u8)
    (accepted : ProductionAflNested.header body strict = .Ok fields)
    (bytes : fields.transport = ci :: tail)
    (selected : ProductionApplicationEntry.controlOutcome (ProductionAflNested.transportSlice fields.transport) ci =
      ok (.Ok information))
    (routed : protocolRoute information = some (protocol, width))
    (supported : Supported protocol)
    (header : ProductionMessageTransport.header (widen width)
      ((ProductionAflNested.transportSlice fields.transport).drop 1#usize) ci = ok (.Ok transport))
    (fits : (start width).val ≤ (ProductionAflNested.transportSlice fields.transport).val.length)
    (clear : ProductionMessageTransport.protection transport = false) :
    let input := ProductionAflNested.transportSlice fields.transport
    ∃ decoded, predicted protocol (input.drop (start width)) decoded ∧
      ProductionWirelessMessageExact.Route body strict
        (ok (authenticated body (packet input ci protocol width transport decoded))) := by
  dsimp only
  obtain ⟨decoded, typed, returned⟩ := clear_body _ ci protocol width transport supported header fits clear
  refine ⟨decoded, typed, ?_⟩
  have route := ProductionWirelessMessageExact.Route.authenticated head accepted bytes selected routed
  simpa [returned, bind_ok] using route

theorem physical (wire : Slice U8) (strict : Bool) (frame : WirelessFrame)
    (protocol : application_message.ApplicationProtocol) (content : Slice U8)
    (packetOfValue : Parsed application_message.ApplicationPayload → Parsed UserDataBlock)
    (typed : ∃ decoded, predicted protocol content decoded ∧
      Route frame.data strict (ok (packetOfValue decoded))) :
    ∃ decoded, predicted protocol content decoded ∧
      (ProductionWireless.frameOutcome wire true (.Ok frame) →
        (if strict then ProductionWirelessDispatch.strict wire else legacy wire) =
          result frame strict (ok (packetOfValue decoded))) ∧
      (strict = false → ProductionWireless.frameOutcome wire false (.Ok frame) →
        crcFree wire = result frame false (ok (packetOfValue decoded))) := by
  obtain ⟨decoded, predictedValue, route⟩ := typed
  refine ⟨decoded, predictedValue, fun link => raw_from_wire wire strict frame _ link route, ?_⟩
  intro compatible link
  subst strict
  exact crc_free_from_wire wire frame _ link route

#print axioms physical
#print axioms direct
#print axioms nested

end ProductionWirelessTypedMessage
