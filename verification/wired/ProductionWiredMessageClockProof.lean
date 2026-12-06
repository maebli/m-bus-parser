import ProductionWiredMessageExactProof
import ProductionWiredClockProof

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer application_message m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot ProductionWiredMessageExact

namespace ProductionWiredMessageClock

noncomputable abbrev expected (data : Slice U8) (ci : U8) (protocol : ApplicationProtocol) (width : U8) :=
  messageWith (fun content => ok (ProductionWiredClock.message protocol content)) data ci protocol width

theorem when_clock (data : Slice U8) (ci : U8) (width : U8) (protocol : ApplicationProtocol)
    (clock : protocol = .ClockSet ∨ protocol = .ClockAdjust) :
    message data ci protocol width = expected data ci protocol width := by
  have check : ApplicationMessage.proof_message_payload protocol =
      fun content => ok (ProductionWiredClock.message protocol content) :=
    funext fun content => ProductionWiredClock.payload_value protocol content clock
  unfold message expected
  rw [check]

theorem direct_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (ordinary : ci ≠ 0x90#u8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci :: tail ∧
      ∀ information protocol width,
        ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) →
        protocolRoute information = some (protocol, width) →
        (protocol = .ClockSet ∨ protocol = .ClockAdjust) →
        parse strict wire = (do
          let decoded ← expected body ci protocol width
          ok (ProductionWiredPayload.packetResult strict frame decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.direct_from_wire wire strict control ci function address tail ordinary link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro information protocol width selected route clock
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ := ran information selected (by simp [route])
  rw [route] at row
  cases row
  simpa only [when_clock body ci width protocol clock] using exactResult

theorem nested_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci content information protocol width,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: content →
        ProductionApplicationEntry.controlOutcome (ProductionAflNested.transportSlice fields.transport) ci =
          ok (.Ok information) →
        protocolRoute information = some (protocol, width) →
        (protocol = .ClockSet ∨ protocol = .ClockAdjust) →
        parse strict wire = (do
          let decoded ← expected (ProductionAflNested.transportSlice fields.transport) ci protocol width
          ok (ProductionWiredPayload.packetResult strict frame (authenticated body decoded))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci content information protocol width accepted nested selected route clock
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ :=
    ran header ci content information accepted nested selected (by simp [route])
  rw [route] at row
  cases row
  simpa only [when_clock (ProductionAflNested.transportSlice header.transport) ci width protocol clock] using exactResult

#print axioms direct_from_wire
#print axioms nested_from_wire

end ProductionWiredMessageClock
