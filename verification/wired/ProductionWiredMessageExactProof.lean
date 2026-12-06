import ProductionMessageControl
import MessageExactOnWired
import ProductionWiredAflProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot

namespace ProductionWiredMessageExact

theorem direct_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (ordinary : ci ≠ 0x90#u8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci :: tail ∧
      ∀ information,
        ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) →
        (protocolRoute information).isSome = true →
        ∃ protocol width, protocolRoute information = some (protocol, width) ∧
          parse strict wire = (do
            let decoded ← message body ci protocol width
            ok (ProductionWiredPayload.packetResult strict frame decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro information selected recognized
  obtain ⟨protocol, width, row, decoded⟩ :=
    application_exact body strict ci tail information bytes ordinary selected recognized
  have dispatch : (if strict then parse_application_layer_strict_afl body else parse_application_layer body) =
      ProductionApplicationEntry.outcome body strict := by
    cases strict
    · exact ProductionApplicationEntry.compatible_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
    · exact ProductionApplicationEntry.strict_afl_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
  rw [dispatch] at decoded
  exact ⟨protocol, width, row, by simpa only [decoded] using ran⟩

theorem nested_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci content information,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: content →
        ProductionApplicationEntry.controlOutcome (ProductionAflNested.transportSlice fields.transport) ci =
          ok (.Ok information) →
        (protocolRoute information).isSome = true →
        ∃ protocol width, protocolRoute information = some (protocol, width) ∧
          parse strict wire = (do
            let decoded ← message (ProductionAflNested.transportSlice fields.transport) ci protocol width
            ok (ProductionWiredPayload.packetResult strict frame (authenticated body decoded))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci content information accepted nested selected recognized
  let input := ProductionAflNested.transportSlice header.transport
  have inner : input.val = ci :: content :=
    (ProductionAflNested.accepted_transport_bytes body strict header accepted).trans nested
  have ordinary : ci ≠ 0x90#u8 := by
    obtain ⟨byte, head, allowed⟩ := AflHeaderProof.accepted_transport_control body.val header
      (ProductionAflNested.accepted_header body strict header accepted)
    rw [nested] at head
    have same : ci = byte := Option.some.inj head
    intro reserved
    subst byte
    subst ci
    exact allowed (by decide)
  obtain ⟨protocol, width, row, decoded⟩ :=
    application_exact input strict ci content information inner ordinary selected recognized
  have applied : UserDataBlock.parse input strict = message input ci protocol width := by
    cases strict <;> exact decoded
  have routed := ProductionAflNested.inner_exact input strict ci (by simp [inner]) ordinary
  rw [ProductionAflNested.outcome, accepted] at ran
  simp only at ran
  rw [← routed, applied] at ran
  refine ⟨protocol, width, ?_, ?_⟩
  · exact row
  rw [ran, Std.bind_assoc]
  congr 1
  funext decoded
  cases decoded <;> simp [authenticated]

theorem direct_from_control_byte (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : Function) (address : Address) (tail : List U8) (protocol : application_message.ApplicationProtocol) (width : U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (row : ProductionMessageControl.wireRoute ci (tail.length + 1) = some (protocol, width)) :
    ∃ frame body, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci :: tail ∧
      parse strict wire = (do let decoded ← message body ci protocol width
                              ok (ProductionWiredPayload.packetResult strict frame decoded)) := by
  have ordinary : ci ≠ 0x90#u8 := by intro marker; simp [ProductionMessageControl.wireRoute, marker] at row
  obtain ⟨frame, body, carries, hasBody, bytes, direct⟩ :=
    direct_from_wire wire strict control ci function address tail ordinary link
  obtain ⟨info, selected, routed⟩ := ProductionMessageControl.identifies body ci protocol width (by simpa [bytes] using row)
  obtain ⟨_, _, found, parsed⟩ := direct info selected (by simp [routed])
  rw [routed] at found
  cases found
  exact ⟨frame, body, carries, hasBody, bytes, parsed⟩

theorem nested_from_control_byte (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body, ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci content protocol width, ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: content →
        ProductionMessageControl.wireRoute ci (content.length + 1) = some (protocol, width) →
        parse strict wire = (do
          let decoded ← message (ProductionAflNested.transportSlice fields.transport) ci protocol width
          ok (ProductionWiredPayload.packetResult strict frame (authenticated body decoded))) := by
  obtain ⟨frame, body, carries, hasBody, bytes, nested⟩ := nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, carries, hasBody, bytes, ?_⟩
  intro fields ci content protocol width header inner row
  obtain ⟨info, selected, routed⟩ := ProductionMessageControl.identifies
    (ProductionAflNested.transportSlice fields.transport) ci protocol width (by
      simpa [(ProductionAflNested.accepted_transport_bytes body strict fields header).trans inner] using row)
  obtain ⟨_, _, found, parsed⟩ := nested fields ci content info header inner selected (by simp [routed])
  rw [routed] at found
  cases found
  exact parsed

#print axioms direct_from_control_byte
#print axioms nested_from_control_byte

#print axioms direct_from_wire
#print axioms nested_from_wire

end ProductionWiredMessageExact
