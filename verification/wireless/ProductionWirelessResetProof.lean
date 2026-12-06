import WirelessResetSubcode
import ProductionWirelessWireApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionApplicationEntry

namespace ProductionWirelessReset

def resetPacket (frame : WirelessFrame) (subcode : m_bus_application_layer.ApplicationResetSubcode) : Packet :=
  ⟨frame, some (.ResetAtApplicationLevel subcode), none, none⟩

def missingPacket (frame : WirelessFrame) (strict : Bool) : core.result.Result Packet MbusError :=
  if allowsEmptyReset then .Ok (resetPacket frame .Unspecified)
  else if strict then .Err (.ApplicationLayerError .InsufficientData)
  else .Ok ⟨frame, none, none, some .InsufficientData⟩

private theorem reset_route (frame : WirelessFrame) (strict : Bool) (after : List U8)
    (body : frame.data.val = 0x50#u8 :: after) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
      (do
        let parsed ← route frame.data strict 0x50#u8 .ResetAtApplicationLevel
        if strict then ok (require (packetOf frame parsed)) else ok (.Ok (packetOf frame parsed))) := by
  have selected : controlOutcome frame.data 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl
  have noEll : ellOnly frame.control_field (0x50#u8 :: after) = none := by
    rfl
  simp [outcomeWith, ProductionRootApplication.assembly, noEll, body, ProductionApplicationEntry.outcome, selected]

theorem subcode_after_link (frame : WirelessFrame) (byte : U8) (tail : List U8)
    (body : frame.data.val = 0x50#u8 :: byte :: tail) :
    ∃ subcode, ProductionResetSubcode.subcodeFields subcode = some (byte.val / 16, byte) ∧
      ∀ strict, outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
        ok (.Ok (resetPacket frame subcode)) := by
  have checked := ProductionResetSubcode.subcode_exact byte
  cases decoded : m_bus_application_layer.ApplicationResetSubcode.from byte with
  | div => simp [decoded] at checked
  | vis _ _ => simp [decoded] at checked
  | ret subcode =>
    rw [decoded, spec_ok] at checked
    refine ⟨subcode, checked, ?_⟩
    intro strict
    rw [reset_route frame strict (byte :: tail) body]
    cases strict <;> simp [route, body, decoded, require, packetOf, resetPacket, RootRecordSelection.selectedRecords]

theorem missing_after_link (frame : WirelessFrame) (strict : Bool)
    (body : frame.data.val = [0x50#u8]) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
      ok (missingPacket frame strict) := by
  rw [reset_route frame strict [] body]
  cases strict <;> cases profile : allowsEmptyReset <;>
    simp [route, body, profile, emptyReset, require, packetOf, resetPacket, missingPacket,
      RootRecordSelection.selectedRecords]

def HandlesReset (read : Bool → Result (core.result.Result Packet MbusError)) (frame : WirelessFrame) : Prop :=
  (∀ (byte : U8) (tail : List U8), frame.data.val = 0x50#u8 :: byte :: tail →
    ∃ subcode, ProductionResetSubcode.subcodeFields subcode = some (byte.val / 16, byte) ∧
      ∀ strict, read strict = ok (.Ok (resetPacket frame subcode))) ∧
  (frame.data.val = [0x50#u8] → ∀ strict, read strict = ok (missingPacket frame strict))

private theorem handles_reset (read : Bool → Result (core.result.Result Packet MbusError))
    (frame : WirelessFrame)
    (assembled : ∀ strict, read strict =
      outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict) :
    HandlesReset read frame := by
  constructor
  · intro byte tail body
    obtain ⟨subcode, fields, application⟩ := subcode_after_link frame byte tail body
    exact ⟨subcode, fields, fun mode => (assembled mode).trans (application mode)⟩
  · intro body mode
    exact (assembled mode).trans (missing_after_link frame mode body)

theorem raw_from_wire (wire : Slice U8) (frame : WirelessFrame)
    (link : ProductionWireless.frameOutcome wire true (.Ok frame)) :
    HandlesReset (fun strict => if strict then ProductionWirelessDispatch.strict wire else legacy wire) frame := by
  obtain ⟨decoded, agrees, compatible, strict⟩ := ProductionWirelessWireApplication.public_raw wire
  have same := ProductionWireless.frameOutcome_unique wire true decoded (.Ok frame) agrees link
  subst decoded
  apply handles_reset
  intro mode
  cases mode
  · exact compatible
  · exact strict

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame → HandlesReset (normalizedApplication data buffer) frame := by
  obtain ⟨wire, written, decoded, bytes, link, _, assembled⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, link, ?_⟩
  intro frame accepted
  subst decoded
  exact handles_reset _ frame assembled

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        HandlesReset (fun strict => if strict then normalizedApplication data buffer true else crcFree wire) frame ∧
        HandlesReset (normalizedApplication data buffer) frame := by
  obtain ⟨wire, written, decoded, bytes, suffix, link, compatible, normalized⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, link, ?_⟩
  intro frame accepted
  subst decoded
  refine ⟨handles_reset _ frame ?_, handles_reset _ frame normalized⟩
  intro strict
  cases strict
  · exact compatible
  · exact normalized true

#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessReset
