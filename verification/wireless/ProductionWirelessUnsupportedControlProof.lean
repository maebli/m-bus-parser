import WirelessCiRecognitionProof
import ProductionWirelessWireApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessUnsupportedControl

theorem ell_only_excluded (control ci : U8) (tail : List U8)
    (unknown : ProductionCiRecognition.recognized ci.val = false) :
    ellOnly control (ci :: tail) = none := by
  have notI : ci ≠ 0x8C#u8 := by rintro rfl; contradiction
  have notIII : ci ≠ 0x8E#u8 := by rintro rfl; contradiction
  unfold ellOnly
  simp only [List.getElem?_cons_zero]
  split <;> first | contradiction | rfl

def packet (frame : WirelessFrame) (ci : U8) : Packet :=
  ⟨frame, none, none, some (.InvalidControlInformation ci)⟩

theorem after_link (frame : WirelessFrame) (strict : Bool) (ci : U8) (tail : List U8)
    (body : frame.data.val = ci :: tail)
    (unknown : ProductionCiRecognition.recognized ci.val = false) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
      ok (if strict then .Err (.ApplicationLayerError (.InvalidControlInformation ci))
        else .Ok (packet frame ci)) := by
  have noEll := ell_only_excluded frame.control_field ci tail unknown
  rw [← body] at noEll
  have rejected := ProductionCiRecognition.rejected_application frame.data strict ci tail body unknown
  cases strict <;>
    simp [outcomeWith, ProductionRootApplication.assembly, noEll, rejected, packetOf, require, packet]

theorem raw_from_wire (data : Slice U8) (frame : WirelessFrame) (ci : U8) (tail : List U8)
    (link : ProductionWireless.frameOutcome data true (.Ok frame))
    (body : frame.data.val = ci :: tail)
    (unknown : ProductionCiRecognition.recognized ci.val = false) :
    legacy data = ok (.Ok (packet frame ci)) ∧
      ProductionWirelessDispatch.strict data = ok (.Err (.ApplicationLayerError (.InvalidControlInformation ci))) := by
  obtain ⟨decoded, agrees, legacy, strict⟩ := ProductionWirelessWireApplication.public_raw data
  have same := ProductionWireless.frameOutcome_unique data true decoded (.Ok frame) agrees link
  subst decoded
  exact ⟨legacy.trans (after_link frame false ci tail body unknown),
    strict.trans (after_link frame true ci tail body unknown)⟩

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ (frame : WirelessFrame) (ci : U8) (tail : List U8), decoded = .Ok frame →
        frame.data.val = ci :: tail → ProductionCiRecognition.recognized ci.val = false →
        normalizedApplication data buffer false = ok (.Ok (packet frame ci)) ∧
        normalizedApplication data buffer true = ok (.Err (.ApplicationLayerError (.InvalidControlInformation ci))) := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame ci tail accepted body unknown
  subst decoded
  exact ⟨(exact false).trans (after_link frame false ci tail body unknown),
    (exact true).trans (after_link frame true ci tail body unknown)⟩

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ (frame : WirelessFrame) (ci : U8) (tail : List U8), decoded = .Ok frame →
        frame.data.val = ci :: tail → ProductionCiRecognition.recognized ci.val = false →
        crcFree wire = ok (.Ok (packet frame ci)) ∧
        normalizedApplication data buffer false = ok (.Ok (packet frame ci)) ∧
        normalizedApplication data buffer true = ok (.Err (.ApplicationLayerError (.InvalidControlInformation ci))) := by
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, compatible, exact⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, agrees, ?_⟩
  intro frame ci tail accepted body unknown
  subst decoded
  exact ⟨compatible.trans (after_link frame false ci tail body unknown),
    (exact false).trans (after_link frame false ci tail body unknown),
    (exact true).trans (after_link frame true ci tail body unknown)⟩

#print axioms ell_only_excluded
#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessUnsupportedControl
