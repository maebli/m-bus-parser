import ProductionWirelessNoTransportProof
import WirelessRecordCursorProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_application_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessNoTransport
open ProductionRecordIterator

namespace ProductionWirelessRecordIterator

def records (frame : WirelessFrame) : DataRecords := ⟨0#usize, recordBytes frame, false⟩

theorem skipped_records (frame : WirelessFrame)
    (padding : ∀ byte ∈ (recordBytes frame).val, Skipped byte) :
    next (records frame) = ok (none, {records frame with offset := (recordBytes frame).len}) := by
  exact skip_to_end (records frame) (by simp [records]) (by simpa [records] using padding)

theorem raw_skipped_stream (data : Slice U8) (frame : WirelessFrame)
    (decoded : link data = ok (.Ok frame))
    (head : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8)
    (padding : ∀ byte ∈ (recordBytes frame).val, Skipped byte) :
    legacy data = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict data = ok (.Ok (packet frame)) ∧
      (packet frame).data_records = some (records frame) ∧
      next (records frame) = ok (none, {records frame with offset := (recordBytes frame).len}) := by
  obtain ⟨compatible, strict⟩ := raw_public data frame decoded head
  exact ⟨compatible, strict, rfl, skipped_records frame padding⟩

open scoped Classical in
theorem normalized_skipped_stream (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        (∀ byte ∈ (recordBytes frame).val, Skipped byte) →
        ∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame)) ∧
          (packet frame).data_records = some (records frame) ∧
          next (records frame) = ok (none, {records frame with offset := (recordBytes frame).len}) := by
  obtain ⟨wire, written, decoded, location, link, application⟩ :=
    normalized_public data buffer
  refine ⟨wire, written, decoded, location, link, ?_⟩
  intro frame selected head padding strict
  exact ⟨application frame selected head strict, rfl, skipped_records frame padding⟩

theorem skip_leading (frame : WirelessFrame) (prefixBytes rest : List U8)
    (body : (recordBytes frame).val = prefixBytes ++ rest)
    (padding : ∀ byte ∈ prefixBytes, Skipped byte) :
    ∃ offset : Usize, offset.val = prefixBytes.length ∧
      (recordBytes frame).val.drop offset.val = rest ∧
      next (records frame) = next {records frame with offset} := by
  obtain ⟨offset, width, _, suffix, result⟩ := skip_prefix prefixBytes rest (records frame)
    (by simp [records]) (by simpa [records] using body) padding
  exact ⟨offset, by simpa [records] using width, suffix, result⟩

#print axioms normalized_skipped_stream
#print axioms skip_leading

end ProductionWirelessRecordIterator
