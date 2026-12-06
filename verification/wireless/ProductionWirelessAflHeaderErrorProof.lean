import WirelessAflNestedProof
import ProductionWirelessWireApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data m_bus_parser.wireless_mbus_link_layer
open m_bus_parser.m_bus_application_layer ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessAflHeaderError

def headerError (bytes : List U8) (error : m_bus_core.ApplicationLayerError) : Prop :=
  bytes.head? = some 0x90#u8 ∧
    AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected bytes) = .Err error

theorem message_length_error (bytes : List U8) (fields : AflHeaderProof.HeaderFields) (length : U16)
    (head : bytes.head? = some 0x90#u8)
    (wellFormed : AflHeaderProof.expected bytes = .Ok fields)
    (present : fields.messageLength = some length) :
    headerError bytes (.InvalidPayload (toStr "AFL message length")) := by
  exact ⟨head, by simp [AflHeaderProof.requireNoMessageLength, wellFormed, present]⟩

theorem length_flag_error (size low high control : U8) (tail : List U8)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, headerError (0x90#u8 :: size :: low :: high :: control :: tail) error := by
  obtain ⟨error, rejected⟩ := AflHeaderProof.wire_length_flag_rejected size low high control tail flag
  exact ⟨error, rfl, rejected⟩

theorem after_link (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError)
    (rejected : headerError frame.data.val error) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) true =
      ok (.Err (.ApplicationLayerError error)) := by
  obtain ⟨head, rejected⟩ := rejected
  have noEll : ellOnly frame.control_field frame.data.val = none := by
    unfold ellOnly
    rw [← List.head?_eq_getElem?, head]
    rfl
  have run := ProductionAflNested.public_dispatch frame.data true head
  change UserDataBlock.parse frame.data true = ProductionAflNested.outcome frame.data true at run
  rw [ProductionPublicDispatch.exact] at run
  simp [outcomeWith, ProductionRootApplication.assembly, noEll, run,
    ProductionAflNested.outcome, ProductionAflNested.header, rejected, packetOf, require]

theorem raw_from_wire (data : Slice U8) (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError)
    (link : ProductionWireless.frameOutcome data true (.Ok frame))
    (rejected : headerError frame.data.val error) :
    ProductionWirelessDispatch.strict data = ok (.Err (.ApplicationLayerError error)) := by
  obtain ⟨decoded, agrees, _, strict⟩ := ProductionWirelessWireApplication.public_raw data
  have same := ProductionWireless.frameOutcome_unique data true decoded (.Ok frame) agrees link
  subst decoded
  exact strict.trans (after_link frame error rejected)

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError), decoded = .Ok frame →
        headerError frame.data.val error →
        normalizedApplication data buffer true = ok (.Err (.ApplicationLayerError error)) := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame error accepted rejected
  subst decoded
  exact (exact true).trans (after_link frame error rejected)

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError), decoded = .Ok frame →
        headerError frame.data.val error →
        normalizedApplication data buffer true = ok (.Err (.ApplicationLayerError error)) := by
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, agrees, ?_⟩
  intro frame error accepted rejected
  subst decoded
  exact (exact true).trans (after_link frame error rejected)

#print axioms message_length_error
#print axioms length_flag_error
#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessAflHeaderError
