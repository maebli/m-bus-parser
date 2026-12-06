import ProductionWiredAflProof
import WiredMessagePublicProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer
open m_bus_core application_message ProductionWiredRoot

namespace ProductionWiredAflMessage

def expected (protocol : ApplicationProtocol) (body : Slice U8) : ProductionAuthentication.Application :=
  match ProductionMessage.commonPayload protocol (body.drop 1#usize) with
  | .Err error => .Err error
  | .Ok _ => .Err ProductionAflFinish.Failure

private theorem from_wire_of (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail))
    (selects : Slice U8 → U8 → ApplicationProtocol → Prop)
    (checked : ∀ input ci protocol, input.val.head? = some ci → selects input ci protocol →
      ci ≠ 0x90#u8 ∧
        (if strict then parse_application_layer_strict_afl input else parse_application_layer input) =
          ok (ProductionMessage.wrapped (ProductionMessage.noHeader protocol input))) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci nestedTail protocol,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: nestedTail →
        selects (ProductionAflNested.transportSlice fields.transport) ci protocol →
        parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
          (expected protocol (ProductionAflNested.transportSlice fields.transport))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci nestedTail protocol accepted transport selected
  let input := ProductionAflNested.transportSlice header.transport
  have inner : input.val = ci :: nestedTail :=
    (ProductionAflNested.accepted_transport_bytes body strict header accepted).trans transport
  obtain ⟨ordinary, context⟩ := checked input ci protocol (by simp [inner]) selected
  have applied : UserDataBlock.parse input strict = ok (ProductionMessage.wrapped (ProductionMessage.noHeader protocol input)) := by
    cases strict <;> exact context
  have routed := ProductionAflNested.inner_exact input strict ci (by simp [inner]) ordinary
  rw [ProductionAflNested.outcome, accepted] at ran
  simp only at ran
  rw [← routed, applied] at ran
  change parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (expected protocol input))
  cases checked : ProductionMessage.commonPayload protocol (input.drop 1#usize) <;>
    simp [expected, ProductionMessage.noHeader, inner, checked, ProductionMessage.wrapped,
      ProductionAflFinish.attach, ProductionAflFinish.selectedHeader] at ran ⊢ <;>
    exact ran

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci nestedTail information protocol,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: nestedTail →
        ProductionMessage.expectedControl ci = some (information, protocol) →
        parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
          (expected protocol (ProductionAflNested.transportSlice fields.transport))) := by
  let selects := fun (_ : Slice U8) ci protocol =>
    ∃ information, ProductionMessage.expectedControl ci = some (information, protocol)
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    from_wire_of wire strict control function address tail link selects (by
      rintro input ci protocol head ⟨information, selected⟩
      refine ⟨?_, ProductionMessage.public_no_header input strict ci information protocol head selected⟩
      rintro rfl
      contradiction)
  exact ⟨frame, body, fields, hasBody, bytes, fun header ci bytes information protocol accepted transport selected =>
    ran header ci bytes protocol accepted transport ⟨information, selected⟩⟩

theorem short_hash_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci nestedTail procedure,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: nestedTail →
        ((ci = 0x92#u8 ∧ procedure = 2#u8) ∨ (ci = 0x93#u8 ∧ procedure = 3#u8)) →
        (ProductionAflNested.transportSlice fields.transport).len < 5#usize →
        parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
          (expected (.LegacyHashProcedure procedure) (ProductionAflNested.transportSlice fields.transport))) := by
  let selects := fun (input : Slice U8) (ci : U8) (protocol : ApplicationProtocol) =>
    ∃ procedure, protocol = .LegacyHashProcedure procedure ∧ input.len < 5#usize ∧
      ((ci = 0x92#u8 ∧ procedure = 2#u8) ∨ (ci = 0x93#u8 ∧ procedure = 3#u8))
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    from_wire_of wire strict control function address tail link selects (by
      rintro input ci protocol head ⟨procedure, rfl, short, selector⟩
      refine ⟨?_, ProductionMessage.public_short_hash input strict ci procedure head selector short⟩
      rcases selector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  exact ⟨frame, body, fields, hasBody, bytes, fun header ci bytes procedure accepted transport selector short =>
    ran header ci bytes (.LegacyHashProcedure procedure) accepted transport ⟨procedure, rfl, short, selector⟩⟩

#print axioms short_hash_from_wire

#print axioms from_wire

end ProductionWiredAflMessage
