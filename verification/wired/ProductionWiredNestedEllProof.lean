import ProductionNestedEllDispatchProof
import ProductionWiredPayloadProof
import WiredRootEllIi

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open extended_link_layer ProductionWiredRoot ProductionApplicationEntry

namespace ProductionWiredNestedEll

theorem from_wire (wire : Slice U8) (third strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci third :: tail)) :
    ∃ frame body, ProductionWired.carries control function address (ci third :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci third :: tail ∧
      parse strict wire = (do let decoded ← step body third strict; ok (ProductionWiredPayload.packetResult strict frame decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ := ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  have same := dispatch body third strict tail bytes
  simpa only [same] using ran

#print axioms from_wire

end ProductionWiredNestedEll
