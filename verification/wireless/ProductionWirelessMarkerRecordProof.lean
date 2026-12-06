import ProductionWirelessRecordIteratorProof
import WirelessMarkerIteratorProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessNoTransport
open ProductionWirelessRecordIterator ProductionRecordIterator ProductionMarkerIterator

namespace ProductionWirelessMarkerRecord

def yieldsMarker (frame : WirelessFrame) (byte : U8) (padding tail : List U8) : Prop :=
  ∃ offset : Usize, offset.val = padding.length ∧
    (packet frame).data_records = some (records frame) ∧
    next (records frame) ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
      record.data = ProductionMarkerRecord.field ((recordBytes frame).drop offset) byte ∧
      record.data_record_header = ⟨ProductionMarkerRecord.raw byte, ProductionMarkerRecord.info byte⟩ ∧
      record.raw_bytes.val = (if byte = 127#u8 then [byte] else byte :: tail) ∧
      after.data = recordBytes frame ∧ after.msb_first = false ∧
      after.offset.val = (if byte = 127#u8 then padding.length + 1 else (recordBytes frame).val.length) ⦄

theorem marker_after_link (frame : WirelessFrame) (byte : U8) (padding tail : List U8)
    (body : (recordBytes frame).val = padding ++ byte :: tail)
    (skipped : ∀ pad ∈ padding, Skipped pad) (marker : ProductionMarkerRecord.Marker byte) :
    yieldsMarker frame byte padding tail := by
  obtain ⟨offset, width, suffix, unchanged⟩ := skip_leading frame padding (byte :: tail) body skipped
  refine ⟨offset, width, rfl, ?_⟩
  rw [unchanged]
  have bytes : ((recordBytes frame).drop offset).val = byte :: tail := by
    simpa [Slice.drop, Slice.from_val] using suffix
  simpa [records, bytes, width] using at_offset {records frame with offset} byte tail suffix marker

theorem raw_from_wire (wire : Slice U8) (frame : WirelessFrame) (byte : U8) (padding tail : List U8)
    (decoded : link wire = ok (.Ok frame))
    (plain : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8)
    (body : (recordBytes frame).val = padding ++ byte :: tail)
    (skipped : ∀ pad ∈ padding, Skipped pad) (marker : ProductionMarkerRecord.Marker byte) :
    legacy wire = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict wire = ok (.Ok (packet frame)) ∧
      yieldsMarker frame byte padding tail := by
  obtain ⟨compatible, strict⟩ := raw_public wire frame decoded plain
  exact ⟨compatible, strict, marker_after_link frame byte padding tail body skipped marker⟩

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        ∀ byte padding tail, (recordBytes frame).val = padding ++ byte :: tail →
          (∀ pad ∈ padding, Skipped pad) → ProductionMarkerRecord.Marker byte →
          (∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame))) ∧
            yieldsMarker frame byte padding tail := by
  obtain ⟨wire, written, decoded, bytes, frameResult, application⟩ := normalized_public data buffer
  refine ⟨wire, written, decoded, bytes, frameResult, ?_⟩
  intro frame selected head byte padding tail body skipped marker
  exact ⟨application frame selected head, marker_after_link frame byte padding tail body skipped marker⟩

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        ∀ byte padding tail, (recordBytes frame).val = padding ++ byte :: tail →
          (∀ pad ∈ padding, Skipped pad) → ProductionMarkerRecord.Marker byte →
          crcFree wire = ok (.Ok (packet frame)) ∧
            (∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame))) ∧
            yieldsMarker frame byte padding tail := by
  obtain ⟨wire, decoded, bytes, frameResult, application⟩ := accepted_format_a data buffer format integrity capacity
  refine ⟨wire, decoded, bytes, frameResult, ?_⟩
  intro frame selected head byte padding tail body skipped marker
  obtain ⟨compatible, strict⟩ := application frame selected head
  exact ⟨compatible, strict, marker_after_link frame byte padding tail body skipped marker⟩

#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessMarkerRecord
