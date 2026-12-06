import ProductionWirelessWireApplicationProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_application_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessNoTransport

def recordBytes (frame : WirelessFrame) : Slice U8 := frame.data.drop 1#usize

def packet (frame : WirelessFrame) : Packet :=
  ⟨frame, some (.VariableDataStructureWithoutTplHeader none (recordBytes frame)),
    some ⟨0#usize, recordBytes frame, false⟩, none⟩

theorem application (data : Slice U8) (strict : Bool)
    (head : data.val.head? = some 0x51#u8 ∨ data.val.head? = some 0x78#u8) :
    ProductionApplicationEntry.outcome data strict =
      ok (.Ok (.VariableDataStructureWithoutTplHeader none (data.drop 1#usize))) := by
  have send : ProductionApplicationEntry.controlOutcome data 0x51#u8 = ok (.Ok .SendData) := rfl
  have receive : ProductionApplicationEntry.controlOutcome data 0x78#u8 =
      ok (.Ok .ApplicationLayerNoTransport) := rfl
  rcases head with sendData | received
  · simp [ProductionApplicationEntry.outcome, sendData, send, ProductionApplicationEntry.route]
  · simp [ProductionApplicationEntry.outcome, received, receive, ProductionApplicationEntry.route]

theorem assembly (frame : WirelessFrame) (strict : Bool)
    (head : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) :
    ProductionRootApplication.assembly frame strict = ok (packet frame) := by
  have ordinary : ellOnly frame.control_field frame.data.val = none := by
    rcases wire : frame.data.val with _ | ⟨byte, rest⟩
    · simp [wire] at head
    · simp only [wire, List.head?_cons, Option.some.injEq] at head
      rcases head with rfl | rfl <;> rfl
  rw [ProductionRootApplication.assembly, ordinary, application frame.data strict head]
  simp [packetOf, RootRecordSelection.selectedRecords, packet, recordBytes]

private theorem outcome (frame : WirelessFrame) (strict : Bool)
    (head : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
      ok (.Ok (packet frame)) := by
  simp [outcomeWith, assembly frame strict head, require, packet]

theorem raw_public (data : Slice U8) (frame : WirelessFrame) (linkOk : link data = ok (.Ok frame))
    (head : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) :
    legacy data = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict data = ok (.Ok (packet frame)) := by
  constructor
  · rw [ProductionRootApplication.legacy_exact data ProductionPublicDispatch.first_byte
      ProductionPublicDispatch.authentication_marker, linkOk, outcome frame false head]
  · rw [ProductionRootApplication.strict_exact data ProductionPublicDispatch.first_byte
      ProductionPublicDispatch.authentication_marker, linkOk, outcome frame true head]

open scoped Classical in
theorem normalized_public (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        ∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame)) := by
  obtain ⟨wire, written, decoded, location, link, _, application⟩ := normalized_from_wire data buffer
  refine ⟨wire, written, decoded, location, link, ?_⟩
  intro frame chosen head strict
  rw [application, chosen, outcome frame strict head]

theorem accepted_format_a (data buffer : Slice U8) (checked : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some checked))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        (crcFree wire = ok (.Ok (packet frame)) ∧
          ∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame))) := by
  obtain ⟨wire, _, decoded, bytes, _, link, crcFreeResult, application⟩ :=
    accepted_format_a_from_wire data buffer checked accepted capacity
  refine ⟨wire, decoded, bytes, link, ?_⟩
  intro frame chosen head
  constructor
  · rw [crcFreeResult, chosen, outcome frame false head]
  · intro strict
    rw [application, chosen, outcome frame strict head]

#print axioms application
#print axioms assembly
#print axioms normalized_public
#print axioms accepted_format_a

end ProductionWirelessNoTransport
