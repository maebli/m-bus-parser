import ProductionAflCommandReturnProof
import ProductionWiredAflProof
import WiredSelectApplicationProof
import WiredResetSubcode

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot ProductionApplicationEntry

namespace ProductionWiredAflCommands

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body, ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields command nestedTail, ProductionAflNested.header body strict = .Ok fields →
        fields.transport = command.ci :: nestedTail →
        parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
          (.Err (failure command (ProductionAflNested.transportSlice fields.transport)))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ := ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header command nestedTail accepted transport
  have result := command_result body (ProductionAflNested.transportSlice header.transport) strict command nestedTail
    ((ProductionAflNested.accepted_transport_bytes body strict header accepted).trans transport)
  have actual : ProductionAflNested.outcome body strict = ok (.Err (failure command (ProductionAflNested.transportSlice header.transport))) := by
    simp only [ProductionAflNested.outcome, accepted]
    rw [← result]
    congr 1
    funext decoded
    cases decoded <;> rfl
  simpa [actual] using ran

#print axioms from_wire

end ProductionWiredAflCommands
