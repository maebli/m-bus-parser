import SignedSampleOnWireless
import ProductionWirelessRecordIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wireless_mbus_link_layer
open m_bus_application_layer ProductionWirelessDispatch ProductionWirelessWireApplication
open ProductionWirelessNoTransport ProductionWirelessRecordIterator ProductionRecordIterator

namespace ProductionWirelessSignedRecord

structure Fields (frame : WirelessFrame) : Prop where
  selected : (packet frame).data_records = some (records frame)
  complete : ∀ (width : ProductionSignedRecord.Width) (code : U8) (field tail : List U8),
    ProductionSignedRecord.Sample (recordBytes frame) width code field tail →
    ProductionSignedRecord.Eligible code → field.length = width.size.val →
    next (records frame) ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
      ProductionSignedRecord.headerAgrees width code record ∧
      record.data.value = some (.Number (ProductionSignedRecord.numberOf false field)) ∧
      record.raw_bytes.val = width.dif :: code :: field ∧ after.offset.val = 2 + field.length ∧
      after.data = recordBytes frame ∧ after.msb_first = false ∧
      after.data.val.drop after.offset.val = tail ⦄
  truncated : ∀ (width : ProductionSignedRecord.Width) (code : U8) (bytes : List U8),
    (recordBytes frame).val = width.dif :: code :: bytes →
    ProductionSignedRecord.Eligible code → bytes.length < width.size.val →
    next (records frame) ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset.val = (recordBytes frame).val.length ∧
      after.data = recordBytes frame ∧ after.msb_first = false ⦄

  stream : ∀ readings tail, (recordBytes frame).val = ProductionSignedRecord.wireBytes readings ++ tail →
    ∃ after, ProductionSignedRecord.Reads (records frame) readings after ∧
      after.data = recordBytes frame ∧ after.msb_first = false ∧
      after.offset.val = (ProductionSignedRecord.wireBytes readings).length ∧
      after.data.val.drop after.offset.val = tail ∧ (tail = [] → next after = ok (none, after))

theorem fields (frame : WirelessFrame) : Fields frame := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro width code field tail sample eligible sized
    apply spec_mono (ProductionSignedRecord.next_integer_with_header (recordBytes frame) false width code field tail sample eligible sized)
    rintro ⟨item, after⟩ ⟨record, cursor, same, header, number, raw, advanced, preserved, order, suffix⟩
    exact ⟨record, cursor, same, header, number, raw, advanced, preserved, order, by simpa [advanced] using suffix⟩
  · intro width code bytes sample eligible short
    exact ProductionSignedRecord.truncated_next (recordBytes frame) false width code bytes sample eligible short

  · intro readings tail source
    exact ProductionSignedRecord.integer_stream_from_start readings tail (recordBytes frame) false source

theorem raw_from_wire (wire : Slice U8) (frame : WirelessFrame)
    (decoded : link wire = ok (.Ok frame))
    (plain : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) :
    legacy wire = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict wire = ok (.Ok (packet frame)) ∧ Fields frame := by
  obtain ⟨compatible, strict⟩ := raw_public wire frame decoded plain
  exact ⟨compatible, strict, fields frame⟩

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
        (∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame))) ∧ Fields frame := by
  obtain ⟨wire, written, decoded, bytes, frameResult, application⟩ := normalized_public data buffer
  refine ⟨wire, written, decoded, bytes, frameResult, ?_⟩
  intro frame selected head
  exact ⟨application frame selected head, fields frame⟩

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        crcFree wire = ok (.Ok (packet frame)) ∧
          (∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame))) ∧ Fields frame := by
  obtain ⟨wire, decoded, bytes, frameResult, application⟩ := accepted_format_a data buffer format integrity capacity
  refine ⟨wire, decoded, bytes, frameResult, ?_⟩
  intro frame selected head
  obtain ⟨compatible, strict⟩ := application frame selected head
  exact ⟨compatible, strict, fields frame⟩

#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessSignedRecord
