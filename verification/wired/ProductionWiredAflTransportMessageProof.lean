import ProductionWiredAflProof
import WiredMessageTransportProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer
open m_bus_core application_message ProductionWiredRoot

namespace ProductionWiredAflTransportMessage

abbrev Application := ProductionAuthentication.Application

def finish (outer : Slice U8) (decoded : Application) : Application :=
  match decoded with
  | .Err error => .Err error
  | .Ok block => ProductionAflFinish.attach outer block

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields kind nestedTail,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = kind.fields.1 :: nestedTail →
        parse strict wire = (do
          let decoded ← ProductionMessageTransport.outcome
            (ProductionAflNested.transportSlice fields.transport) kind
          ok (ProductionWiredPayload.packetResult strict frame (finish body decoded))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header kind nestedTail accepted transport
  let input := ProductionAflNested.transportSlice header.transport
  have inner : input.val = kind.fields.1 :: nestedTail :=
    (ProductionAflNested.accepted_transport_bytes body strict header accepted).trans transport
  have head : input.val.head? = some kind.fields.1 := by simp [inner]
  have ordinary : kind.fields.1 ≠ 0x90#u8 := by cases kind <;> decide
  have exactTransport := ProductionMessageTransport.from_wire input strict kind head
  have applied : UserDataBlock.parse input strict = ProductionMessageTransport.outcome input kind := by
    cases strict <;> exact exactTransport
  have routed := ProductionAflNested.inner_exact input strict kind.fields.1 head ordinary
  rw [ProductionAflNested.outcome, accepted] at ran
  simp only at ran
  rw [← routed, applied] at ran
  rw [ran, Std.bind_assoc]
  congr 1
  funext decoded
  cases decoded <;> simp [finish]

#print axioms from_wire

end ProductionWiredAflTransportMessage
