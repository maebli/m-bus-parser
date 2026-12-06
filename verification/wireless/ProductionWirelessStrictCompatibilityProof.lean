import WirelessApplicationStrictCompatibilityProof
import ProductionWirelessWireApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessStrictCompatibility

def frameIndependent (frame : WirelessFrame) : Prop :=
  ProductionApplicationStrictCompatibility.direct frame.data.val = true ∨
    (ellOnly frame.control_field frame.data.val).isSome

def independent : core.result.Result WirelessFrame FrameError → Prop
  | .Err _ => True
  | .Ok frame => frameIndependent frame

def strictResult : core.result.Result Packet MbusError → core.result.Result Packet MbusError
  | .Err error => .Err error
  | .Ok packet => require packet

theorem assembly_agrees (frame : WirelessFrame) (ordinary : frameIndependent frame) :
    ProductionRootApplication.assembly frame true = ProductionRootApplication.assembly frame false := by
  unfold ProductionRootApplication.assembly
  cases selection : ellOnly frame.control_field frame.data.val with
  | some _ => rfl
  | none =>
    have direct : ProductionApplicationStrictCompatibility.direct frame.data.val = true := by
      simpa [frameIndependent, selection] using ordinary
    rw [ProductionApplicationStrictCompatibility.application_agrees frame.data direct]

private theorem outcome_agrees (decoded : core.result.Result WirelessFrame FrameError)
    (ordinary : independent decoded) :
    outcomeWith ProductionRootApplication.assembly (ok decoded) true =
      (do
        let compatible ← outcomeWith ProductionRootApplication.assembly (ok decoded) false
        ok (strictResult compatible)) := by
  cases decoded with
  | Err error => simp [outcomeWith, strictResult]
  | Ok frame =>
    unfold outcomeWith
    simp only [bind_ok]
    rw [assembly_agrees frame ordinary]
    simp [strictResult, Std.bind_assoc]

theorem raw_from_wire (wire : Slice U8)
    (ordinary : ∀ frame, ProductionWireless.frameOutcome wire true (.Ok frame) → frameIndependent frame) :
    ProductionWirelessDispatch.strict wire = (do let parsed ← legacy wire; ok (strictResult parsed)) := by
  obtain ⟨decoded, link, compatible, strict⟩ := ProductionWirelessWireApplication.public_raw wire
  have selected : independent decoded := by
    cases decoded with
    | Err error => trivial
    | Ok frame => exact ordinary frame link
  rw [strict, compatible]
  exact outcome_agrees decoded selected

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      (independent decoded → normalizedApplication data buffer true =
        (do let parsed ← normalizedApplication data buffer false; ok (strictResult parsed))) := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, application⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro ordinary
  rw [application true, application false]
  exact outcome_agrees decoded ordinary

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      normalizedApplication data buffer false = crcFree wire ∧
      (independent decoded → normalizedApplication data buffer true =
        (do let parsed ← crcFree wire; ok (strictResult parsed))) := by
  obtain ⟨wire, written, decoded, bytes, suffix, link, compatible, application⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, link, (application false).trans compatible.symm, ?_⟩
  intro ordinary
  rw [application true, compatible]
  exact outcome_agrees decoded ordinary

#print axioms assembly_agrees
#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessStrictCompatibility
