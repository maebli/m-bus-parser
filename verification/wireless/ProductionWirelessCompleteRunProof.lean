import ProductionWirelessWireApplicationProof
import RecordCompleteRunOnWireless
import FixedFieldExtentOnWireless
import Real32ExtentOnWireless

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_application_layer m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionRecordCompleteRun
open ProductionWiredFieldExtent

namespace ProductionWirelessCompleteRun

private theorem packet_offset (frame : WirelessFrame) (application : AppResult) (start : DataRecords)
    (selected : (packetOf frame application).data_records = some start) :
    start.offset = 0#usize := by
  cases application with
  | Err error => simp [packetOf] at selected
  | Ok block =>
    change RootRecordSelection.selectedRecords block = some start at selected
    cases block <;> simp [RootRecordSelection.selectedRecords] at selected
    · rw [← selected.2]
    · rw [← selected.2.2]
    · rw [← selected]

private theorem assembly_offset (frame : WirelessFrame) (strict : Bool) (packet : Packet)
    (start : DataRecords) (returned : ProductionRootApplication.assembly frame strict = ok packet)
    (selected : packet.data_records = some start) : start.offset = 0#usize := by
  unfold ProductionRootApplication.assembly at returned
  cases decision : ellOnly frame.control_field frame.data.val with
  | some format =>
    simp only [decision] at returned
    cases result : ExtendedLinkProof.expected format (frame.data.val.drop 1) with
    | Err error =>
      rw [result] at returned
      have same := Result.ok_injective returned
      subst packet
      exact packet_offset _ _ start selected
    | Ok layer =>
      obtain ⟨ell, consumed⟩ := layer
      rw [result] at returned
      have same := Result.ok_injective returned
      subst packet
      exact packet_offset _ _ start selected
  | none =>
    simp only [decision] at returned
    cases app : ProductionApplicationEntry.outcome frame.data strict with
    | div => simp [app] at returned
    | vis error next => simp [app] at returned
    | ret result =>
      simp [app] at returned
      subst packet
      exact packet_offset _ _ start selected

private theorem outcome_offset (decoded : core.result.Result WirelessFrame FrameError) (strict : Bool)
    (packet : Packet) (start : DataRecords)
    (returned : outcomeWith ProductionRootApplication.assembly (ok decoded) strict = ok (.Ok packet))
    (selected : packet.data_records = some start) : start.offset = 0#usize := by
  cases decoded with
  | Err error => simp [outcomeWith] at returned
  | Ok frame =>
    unfold outcomeWith at returned
    cases assembled : ProductionRootApplication.assembly frame strict with
    | div => simp [assembled] at returned
    | vis error next => simp [assembled] at returned
    | ret application =>
      simp only [bind_ok, assembled] at returned
      cases strict
      · simp at returned
        subst packet
        exact assembly_offset frame false _ start assembled selected
      · cases issue : application.application_error <;> simp [require, issue] at returned
        subst packet
        exact assembly_offset frame true _ start assembled selected

def PacketRun (packet : Packet) : Prop :=
  packet.data_records = none ∨ ∃ start,
    packet.data_records = some start ∧ start.offset = 0#usize ∧ CompleteRun start

private theorem after_link (fields : FieldStagesReturn)
    (decoded : core.result.Result WirelessFrame FrameError) (strict : Bool) (packet : Packet)
    (returned : outcomeWith ProductionRootApplication.assembly (ok decoded) strict = ok (.Ok packet)) :
    PacketRun packet := by
  cases selected : packet.data_records with
  | none => exact Or.inl selected
  | some start =>
    have zero := outcome_offset decoded strict packet start returned selected
    exact Or.inr ⟨start, selected, zero, run_from_start fields start zero⟩

theorem raw_from_wire (fields : FieldStagesReturn) (data : Slice U8) (strict : Bool) (packet : Packet)
    (returned : (if strict then ProductionWirelessDispatch.strict data else legacy data) = ok (.Ok packet)) :
    PacketRun packet := by
  obtain ⟨decoded, _, compatible, required⟩ := ProductionWirelessWireApplication.public_raw data
  cases strict
  · exact after_link fields decoded false packet (compatible.symm.trans returned)
  · exact after_link fields decoded true packet (required.symm.trans returned)

theorem crc_free_from_wire (fields : FieldStagesReturn) (data : Slice U8) (packet : Packet)
    (returned : crcFree data = ok (.Ok packet)) : PacketRun packet := by
  obtain ⟨decoded, _, parsed⟩ := ProductionRootApplication.from_wire data false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  change crcFree data = _ at parsed
  exact after_link fields decoded false packet (parsed.symm.trans returned)

theorem normalized_from_wire (fields : FieldStagesReturn)
    (data buffer : Slice U8) (strict : Bool) (packet : Packet)
    (returned : normalizedApplication data buffer strict = ok (.Ok packet)) : PacketRun packet := by
  obtain ⟨_, _, decoded, _, _, _, parsed⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  exact after_link fields decoded strict packet ((parsed strict).symm.trans returned)

theorem accepted_format_a_from_wire (fields : FieldStagesReturn) (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      (∀ packet, crcFree wire = ok (.Ok packet) → PacketRun packet) ∧
      (∀ strict packet, normalizedApplication data buffer strict = ok (.Ok packet) → PacketRun packet) := by
  obtain ⟨wire, written, decoded, bytes, suffix, frame, compatible, parsed⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  exact ⟨wire, written, decoded, bytes, suffix, frame,
    fun packet returned => after_link fields decoded false packet (compatible.symm.trans returned),
    fun strict packet returned => after_link fields decoded strict packet ((parsed strict).symm.trans returned)⟩

theorem field_stages (variableExtent : CodingExtent .VariableLength) : FieldStagesReturn := by
  apply field_stages_of_extent
  apply ProductionWiredFixedFieldExtent.covered
  intro kind remaining
  cases kind <;> simp [ProductionWiredFixedFieldExtent.Remaining] at remaining
  · exact ProductionWiredReal32Extent.extent
  · exact variableExtent

theorem raw_from_wire_of_variable (variableExtent : CodingExtent .VariableLength)
    (data : Slice U8) (strict : Bool) (packet : Packet)
    (returned : (if strict then ProductionWirelessDispatch.strict data else legacy data) = ok (.Ok packet)) :
    PacketRun packet :=
  raw_from_wire (field_stages variableExtent) data strict packet returned

theorem normalized_from_wire_of_variable (variableExtent : CodingExtent .VariableLength)
    (data buffer : Slice U8) (strict : Bool) (packet : Packet)
    (returned : normalizedApplication data buffer strict = ok (.Ok packet)) :
    PacketRun packet :=
  normalized_from_wire (field_stages variableExtent) data buffer strict packet returned

#print axioms field_stages
#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessCompleteRun
