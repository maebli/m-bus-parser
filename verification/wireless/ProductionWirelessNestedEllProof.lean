import ProductionApplicationEllIIProof
import NestedEllDispatchOnWireless
import ProductionWirelessEnvelopeReturnProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data m_bus_application_layer extended_link_layer
open m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessWireApplication ProductionWirelessDispatch

namespace ProductionWirelessNestedEll

inductive Route (bytes : List U8) : Type where
  | firstOrThird (third : Bool) (tail : List U8)
      (wire : bytes = ProductionWiredNestedEll.ci third :: tail)
  | second (tail : List U8) (wire : bytes = 0x8D#u8 :: tail)

def ellOnlyApplication (bytes : List U8) (format : EllFormat) : AppResult :=
  match ExtendedLinkProof.expected format (bytes.drop 1) with
  | .Ok (ell, _) => .Ok (.ExtendedLinkLayerOnly ell)
  | .Err error => .Err error

noncomputable def application (frame : WirelessFrame) (strict : Bool)
    (route : Route frame.data.val) : Result AppResult :=
  match route with
  | .firstOrThird third _ _ =>
    match ellOnly frame.control_field frame.data.val with
    | some format => ok (ellOnlyApplication frame.data.val format)
    | none => ProductionWiredNestedEll.step frame.data third strict
  | .second _ _ => ProductionApplicationEllII.application frame.data strict

noncomputable def packet (frame : WirelessFrame) (strict : Bool) (route : Route frame.data.val) :
    Result (core.result.Result Packet MbusError) := do
  let decoded ← application frame strict route
  let value := packetOf frame decoded
  ok (if strict then require value else .Ok value)

theorem assembly (frame : WirelessFrame) (strict : Bool) (route : Route frame.data.val) :
    ProductionRootApplication.assembly frame strict =
      (do let decoded ← application frame strict route; ok (packetOf frame decoded)) := by
  cases route with
  | firstOrThird third tail bytes =>
    simp only [application, ProductionRootApplication.assembly]
    cases selected : ellOnly frame.control_field frame.data.val with
    | none => rw [ProductionWiredNestedEll.dispatch frame.data third strict tail bytes]
    | some format =>
      cases decoded : ExtendedLinkProof.expected format frame.data.val.tail with
      | Err error => simp [ellOnlyApplication, decoded]
      | Ok fields => rcases fields with ⟨ell, width⟩; simp [ellOnlyApplication, decoded]
  | second tail bytes =>
    have noEll : ellOnly frame.control_field frame.data.val = none := by rw [bytes]; rfl
    have head : frame.data.val.head? = some 0x8D#u8 := by rw [bytes]; rfl
    have decoded := ProductionApplicationEllII.application_exact frame.data strict head
    rw [ProductionPublicDispatch.exact] at decoded
    simp [ProductionRootApplication.assembly, application, noEll, decoded]

theorem after_link (frame : WirelessFrame) (strict : Bool) (route : Route frame.data.val) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict = packet frame strict route := by
  unfold outcomeWith
  simp only [bind_ok]
  rw [assembly frame strict route]
  cases strict <;> simp [packet, Std.bind_assoc]

theorem raw_from_wire (wire : Slice U8) (strict : Bool) (frame : WirelessFrame)
    (link : ProductionWireless.frameOutcome wire true (.Ok frame)) (route : Route frame.data.val) :
    (if strict then ProductionWirelessDispatch.strict wire else legacy wire) = packet frame strict route := by
  obtain ⟨decoded, agrees, compatible, checked⟩ := ProductionWirelessWireApplication.public_raw wire
  have same := ProductionWireless.frameOutcome_unique wire true decoded (.Ok frame) agrees link
  subst decoded
  cases strict
  · exact compatible.trans (after_link frame false route)
  · exact checked.trans (after_link frame true route)

theorem crc_free_from_wire (wire : Slice U8) (frame : WirelessFrame)
    (link : ProductionWireless.frameOutcome wire false (.Ok frame)) (route : Route frame.data.val) :
    crcFree wire = packet frame false route := by
  obtain ⟨decoded, agrees, parsed⟩ := ProductionRootApplication.from_wire wire false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  have same := ProductionWireless.frameOutcome_unique wire false decoded (.Ok frame) agrees link
  subst decoded
  exact parsed.trans (after_link frame false route)

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) (strict : Bool) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame (route : Route frame.data.val), decoded = .Ok frame →
        normalizedApplication data buffer strict = packet frame strict route := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame route accepted
  subst decoded
  exact (exact strict).trans (after_link frame strict route)

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame) (strict : Bool)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame (route : Route frame.data.val), decoded = .Ok frame →
        normalizedApplication data buffer strict = packet frame strict route := by
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, agrees, ?_⟩
  intro frame route accepted
  subst decoded
  exact (exact strict).trans (after_link frame strict route)

theorem nested_trace (frame : WirelessFrame) (strict third : Bool) (tail : List U8)
    (bytes : frame.data.val = ProductionWiredNestedEll.ci third :: tail)
    (notEllOnly : ellOnly frame.control_field frame.data.val = none)
    (value : AppResult) (trace : ProductionWiredNestedEll.Trace strict frame.data value) :
    packet frame strict (.firstOrThird third tail bytes) =
      ok (if strict then require (packetOf frame value) else .Ok (packetOf frame value)) := by
  have decoded := ProductionWiredNestedEll.trace_exact strict trace
  rw [ProductionWiredNestedEll.dispatch _ _ _ _ bytes] at decoded
  simp [packet, application, notEllOnly, decoded]

theorem nested_trace_exists (leaves : ProductionWirelessEnvelopeReturn.ApplicationReturns)
    (frame : WirelessFrame) (strict third : Bool) (tail : List U8)
    (bytes : frame.data.val = ProductionWiredNestedEll.ci third :: tail)
    (notEllOnly : ellOnly frame.control_field frame.data.val = none) :
    ∃ value, ProductionWiredNestedEll.Trace strict frame.data value ∧
      packet frame strict (.firstOrThird third tail bytes) =
        ok (if strict then require (packetOf frame value) else .Ok (packetOf frame value)) := by
  obtain ⟨value, history⟩ := ProductionWiredNestedEll.trace_exists (strict := strict)
    (fun body _ => by simpa only [ProductionWiredEnvelopeReturn.Returns, ProductionPublicDispatch.exact] using leaves body strict) frame.data
  exact ⟨value, history, nested_trace frame strict third tail bytes notEllOnly value history⟩

theorem successful_contents (frame : WirelessFrame) (strict : Bool) (route : Route frame.data.val)
    (result : Packet) (returned : packet frame strict route = ok (.Ok result)) :
    ∃ value, application frame strict route = ok value ∧ result = packetOf frame value := by
  have retained (app : AppResult) (same : (if strict then require (packetOf frame app)
      else .Ok (packetOf frame app)) = .Ok result) : result = packetOf frame app := by
    cases strict <;> cases app <;> simp [require, packetOf] at same
    all_goals exact same.symm
  unfold packet at returned
  cases observed : application frame strict route using Result.cases
  case ret value =>
    rw [observed, bind_ok, Result.ok.injEq] at returned
    exact ⟨value, rfl, retained _ returned⟩
  case vis => simp [observed] at returned
  case div => simp [observed] at returned

theorem successful_identity (frame : WirelessFrame) (strict : Bool) (route : Route frame.data.val)
    (result : Packet) (returned : packet frame strict route = ok (.Ok result)) :
    result.frame = frame := by
  obtain ⟨value, _, same⟩ := successful_contents frame strict route result returned
  rw [same]
  cases value <;> rfl

#print axioms assembly
#print axioms nested_trace
#print axioms nested_trace_exists
#print axioms successful_identity
#print axioms raw_from_wire
#print axioms crc_free_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessNestedEll
