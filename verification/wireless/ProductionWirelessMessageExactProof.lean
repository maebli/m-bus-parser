import ProductionMessageControl
import MessageExactOnWireless
import ProductionWirelessWireApplicationProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data m_bus_application_layer m_bus_core
open m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessWireApplication ProductionWirelessDispatch

namespace ProductionWirelessMessageExact

inductive Route (body : Slice U8) (strict : Bool) : Result (Parsed UserDataBlock) → Prop where
  | direct {ci tail information protocol width}
      (bytes : body.val = ci :: tail) (ordinary : ci ≠ 0x90#u8)
      (selected : ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information))
      (routed : protocolRoute information = some (protocol, width)) :
      Route body strict (message body ci protocol width)
  | authenticated {fields ci tail information protocol width}
      (head : body.val.head? = some 0x90#u8)
      (header : ProductionAflNested.header body strict = .Ok fields)
      (bytes : fields.transport = ci :: tail)
      (selected : ProductionApplicationEntry.controlOutcome
        (ProductionAflNested.transportSlice fields.transport) ci = ok (.Ok information))
      (routed : protocolRoute information = some (protocol, width)) :
      Route body strict (do
        let decoded ← message (ProductionAflNested.transportSlice fields.transport) ci protocol width
        ok (authenticated body decoded))

private theorem identified (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (information : ControlInformation) (protocol : application_message.ApplicationProtocol) (width : U8)
    (bytes : body.val = ci :: tail) (ordinary : ci ≠ 0x90#u8)
    (selected : ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information))
    (routed : protocolRoute information = some (protocol, width)) :
    UserDataBlock.parse body strict = message body ci protocol width := by
  obtain ⟨_, _, row, parsed⟩ := application_exact body strict ci tail information bytes ordinary selected
    (by simp [routed])
  rw [routed] at row
  cases row
  cases strict <;> exact parsed

theorem route_exact_at_body (body : Slice U8) (strict : Bool) (expected : Result (Parsed UserDataBlock))
    (route : Route body strict expected) :
    (∃ ci tail, body.val = ci :: tail ∧ ci ≠ 0x8C#u8 ∧ ci ≠ 0x8E#u8) ∧
      ProductionApplicationEntry.outcome body strict = expected := by
  rw [← ProductionPublicDispatch.exact]
  cases route with
  | @direct ci tail information protocol width bytes ordinary selected routed =>
    have nonEll : ci ≠ 0x8C#u8 ∧ ci ≠ 0x8E#u8 := by
      constructor <;> intro same <;> subst ci
      · change ok (core.result.Result.Ok ControlInformation.ExtendedLinkLayerI) = _ at selected
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at selected
        cases selected
        contradiction
      · change ok (core.result.Result.Ok ControlInformation.ExtendedLinkLayerIII) = _ at selected
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at selected
        cases selected
        contradiction
    exact ⟨⟨ci, tail, bytes, nonEll⟩, identified body strict ci tail information protocol width bytes ordinary selected routed⟩
  | @authenticated fields ci tail information protocol width head header bytes selected routed =>
    obtain ⟨outerTail, outerBytes⟩ := List.head?_eq_some_iff.mp head
    refine ⟨⟨0x90#u8, outerTail, outerBytes, by decide, by decide⟩, ?_⟩
    have actualBytes := (ProductionAflNested.accepted_transport_bytes body strict fields header).trans bytes
    have ordinary : ci ≠ 0x90#u8 := by
      obtain ⟨byte, innerHead, allowed⟩ := AflHeaderProof.accepted_transport_control body.val fields
        (ProductionAflNested.accepted_header body strict fields header)
      rw [bytes] at innerHead
      have same : ci = byte := Option.some.inj innerHead
      intro reserved
      subst byte
      subst ci
      exact allowed (by decide)
    have inner := identified _ strict ci tail information protocol width actualBytes ordinary selected routed
    have innerHead : (ProductionAflNested.transportSlice fields.transport).val.head? = some ci := by
      rw [actualBytes]
      rfl
    have exactInner := ProductionAflNested.inner_exact _ strict ci innerHead ordinary
    have exactOuter := ProductionAflNested.public_dispatch body strict head
    have run : UserDataBlock.parse body strict = ProductionAflNested.outcome body strict := by
      cases strict <;> exact exactOuter
    rw [run, ProductionAflNested.outcome, header]
    simp only
    rw [← exactInner, inner]
    congr 1
    funext decoded
    cases decoded <;> rfl

noncomputable def result (frame : WirelessFrame) (strict : Bool) (expected : Result (Parsed UserDataBlock)) :
    Result (core.result.Result Packet MbusError) := do
  let decoded ← expected
  let packet := packetOf frame decoded
  ok (if strict then require packet else .Ok packet)

theorem after_link (frame : WirelessFrame) (strict : Bool) (expected : Result (Parsed UserDataBlock))
    (route : Route frame.data strict expected) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict = result frame strict expected := by
  obtain ⟨⟨ci, tail, bytes, notI, notIII⟩, dispatch⟩ := route_exact_at_body frame.data strict expected route
  have noEll : ellOnly frame.control_field frame.data.val = none := by
    rw [bytes, ellOnly]
    simp only [List.getElem?_cons_zero]
    split <;> first | contradiction | rfl
  cases strict <;>
    simp [outcomeWith, ProductionRootApplication.assembly, noEll, dispatch, result, Std.bind_assoc]

theorem raw_from_wire (wire : Slice U8) (strict : Bool) (frame : WirelessFrame)
    (expected : Result (Parsed UserDataBlock))
    (link : ProductionWireless.frameOutcome wire true (.Ok frame))
    (route : Route frame.data strict expected) :
    (if strict then ProductionWirelessDispatch.strict wire else legacy wire) = result frame strict expected := by
  obtain ⟨decoded, agrees, compatible, checked⟩ := ProductionWirelessWireApplication.public_raw wire
  have same := ProductionWireless.frameOutcome_unique wire true decoded (.Ok frame) agrees link
  subst decoded
  exact (by cases strict; exact compatible; exact checked :
    (if strict then ProductionWirelessDispatch.strict wire else legacy wire) =
      outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict).trans
        (after_link frame strict expected route)

theorem crc_free_from_wire (wire : Slice U8) (frame : WirelessFrame)
    (expected : Result (Parsed UserDataBlock))
    (link : ProductionWireless.frameOutcome wire false (.Ok frame))
    (route : Route frame.data false expected) :
    crcFree wire = result frame false expected := by
  obtain ⟨decoded, agrees, parsed⟩ := ProductionRootApplication.from_wire wire false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  have same := ProductionWireless.frameOutcome_unique wire false decoded (.Ok frame) agrees link
  subst decoded
  exact parsed.trans (after_link frame false expected route)

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) (strict : Bool) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame expected, decoded = .Ok frame → Route frame.data strict expected →
        normalizedApplication data buffer strict = result frame strict expected := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame expected accepted route
  subst decoded
  exact (exact strict).trans (after_link frame strict expected route)

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame) (strict : Bool)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame expected, decoded = .Ok frame → Route frame.data strict expected →
        normalizedApplication data buffer strict = result frame strict expected := by
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, agrees, ?_⟩
  intro frame expected accepted route
  subst decoded
  exact (exact strict).trans (after_link frame strict expected route)

theorem direct_from_control_byte (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (protocol : application_message.ApplicationProtocol) (width : U8) (bytes : body.val = ci :: tail)
    (row : ProductionMessageControl.wireRoute ci (tail.length + 1) = some (protocol, width)) :
    Route body strict (message body ci protocol width) := by
  have ordinary : ci ≠ 0x90#u8 := by intro marker; simp [ProductionMessageControl.wireRoute, marker] at row
  obtain ⟨info, selected, routed⟩ := ProductionMessageControl.identifies body ci protocol width (by simpa [bytes] using row)
  exact .direct bytes ordinary selected routed

theorem nested_from_control_byte (body : Slice U8) (strict : Bool)
    (head : body.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (header : ProductionAflNested.header body strict = .Ok fields) (ci : U8) (tail : List U8)
    (bytes : fields.transport = ci :: tail) (protocol : application_message.ApplicationProtocol) (width : U8)
    (row : ProductionMessageControl.wireRoute ci (tail.length + 1) = some (protocol, width)) :
    Route body strict (do
      let decoded ← message (ProductionAflNested.transportSlice fields.transport) ci protocol width
      ok (authenticated body decoded)) := by
  obtain ⟨info, selected, routed⟩ := ProductionMessageControl.identifies
    (ProductionAflNested.transportSlice fields.transport) ci protocol width (by
      simpa [(ProductionAflNested.accepted_transport_bytes body strict fields header).trans bytes] using row)
  exact .authenticated head header bytes selected routed

#print axioms direct_from_control_byte
#print axioms nested_from_control_byte

#print axioms route_exact_at_body
#print axioms raw_from_wire
#print axioms crc_free_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessMessageExact
