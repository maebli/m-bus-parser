import FixedDecimalOnWireless
import ProductionWirelessRecordIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wireless_mbus_link_layer
open m_bus_application_layer variable_user_data
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessNoTransport
open ProductionWirelessRecordIterator ProductionRecordIterator ProductionFixedDecimalRecord

namespace ProductionWirelessBcdRecord

structure Fields (frame : WirelessFrame) : Prop where
  selected : (packet frame).data_records = some (records frame)
  complete : ∀ (width : Width) (code : U8) (field tail : List U8) (total : U64) (negative : Bool),
    (recordBytes frame).val = width.dif :: code :: (field ++ tail) →
    ProductionSignedRecord.Eligible code → field.length = width.size.val →
    ProductionBcd.magnitude field.reverse = .Ok (total.val, negative) →
    next (records frame) ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
      ProductionSignedRecord.primaryHeaderAgrees width.dif code width.info record ∧
      record.data.value = some (.Number (numberOf total negative)) ∧
      record.raw_bytes.val = width.dif :: code :: field ∧ after.offset.val = 2 + field.length ∧
      after.data = recordBytes frame ∧ after.msb_first = false ∧
      after.data.val.drop after.offset.val = tail ⦄
  invalid : ∀ (width : Width) (code : U8) (field tail : List U8) (error : DataRecordError),
    (recordBytes frame).val = width.dif :: code :: (field ++ tail) →
    ProductionSignedRecord.Eligible code → field.length = width.size.val →
    ProductionBcd.magnitude field.reverse = .Err error →
    next (records frame) ⦃ fun (item, after) => item = some (.Err error) ∧
      after.data = recordBytes frame ∧ after.msb_first = false ∧
      after.offset.val = 2 + field.length ∧ after.data.val.drop after.offset.val = tail ⦄
  truncated : ∀ (width : Width) (code : U8) (field : List U8),
    (recordBytes frame).val = width.dif :: code :: field →
    ProductionSignedRecord.Eligible code → field.length < width.size.val →
    next (records frame) ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = recordBytes frame ∧ after.msb_first = false ⦄

theorem fields (frame : WirelessFrame) : Fields frame := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro width code field tail total negative source eligible sized digits
    simpa [records] using at_offset (records frame) width code field tail total negative
      (by simpa [records] using source) eligible sized (by simpa [records] using digits)
  · intro width code field tail error source eligible sized bad
    simpa [records] using invalid_at_offset (records frame) width code field tail error
      (by simpa [records] using source) eligible sized (by simpa [records] using bad)
  · intro width code field source eligible short
    exact truncated_at_offset (records frame) width code field (by simpa [records] using source) eligible short

theorem raw_from_wire (wire : Slice U8) (frame : WirelessFrame)
    (decoded : ProductionWireless.frameOutcome wire true (.Ok frame))
    (plain : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) :
    legacy wire = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict wire = ok (.Ok (packet frame)) ∧ Fields frame := by
  have convert : ProductionWireless.OptionLaw := by
    intro value
    cases value <;> rfl
  have thenSome : ProductionWireless.ThenSomeLaw := by
    intro keep value
    cases keep <;> rfl
  have linked : link wire = ok (.Ok frame) :=
    (ProductionWireless.compatible_exact wire (.Ok frame) rfl convert thenSome rfl).mpr decoded
  obtain ⟨compatible, strict⟩ := raw_public wire frame linked plain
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

end ProductionWirelessBcdRecord
