import SignedSampleOnWired
import ProductionWiredClearRecordsProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer m_bus_core ProductionWiredRoot ProductionRecordIterator

namespace ProductionWiredSignedRecord

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : Function) (address : Address) (width : ProductionSignedRecord.Width)
    (field tail : List U8)
    (link : ProductionWired.predict wire.val =
      .payload control function address (ci :: width.dif :: code :: (field ++ tail)))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (eligible : ProductionSignedRecord.Eligible code) (sized : field.length = width.size.val) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      next records ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
        ProductionSignedRecord.headerAgrees width code record ∧
        record.data.value = some (.Number (ProductionSignedRecord.numberOf false field)) ∧
        record.raw_bytes.val = width.dif :: code :: field ∧ after.offset.val = 2 + field.length ∧
        after.data = records.data ∧ after.msb_first = false ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  obtain ⟨frame, body, _, _, bytes, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (width.dif :: code :: (field ++ tail)) link plain
  refine ⟨_, ⟨0#usize, body.drop 1#usize, false⟩, parsed, rfl, ?_⟩
  apply spec_mono (ProductionSignedRecord.next_integer_with_header (body.drop 1#usize) false width code field tail bytes eligible sized)
  rintro ⟨item, after⟩ ⟨record, cursor, same, header, number, raw, advanced, preserved, order, suffix⟩
  exact ⟨record, cursor, same, header, number, raw, advanced, preserved, order, by simpa [advanced] using suffix⟩

theorem truncated_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : Function) (address : Address) (width : ProductionSignedRecord.Width) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: width.dif :: code :: bytes))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : ProductionSignedRecord.Eligible code)
    (short : bytes.length < width.size.val) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      next records ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
        after.offset.val = records.data.val.length ∧ after.data = records.data ∧ after.msb_first = false ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (width.dif :: code :: bytes) link plain
  exact ⟨_, ⟨0#usize, body.drop 1#usize, false⟩, parsed, rfl,
    ProductionSignedRecord.truncated_next (body.drop 1#usize) false width code bytes source eligible short⟩

theorem stream_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : Function) (address : Address) (readings : List ProductionSignedRecord.SignedReading) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (ProductionSignedRecord.wireBytes readings ++ tail))) (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) :
    ∃ packet records finalState, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      ProductionSignedRecord.Reads records readings finalState ∧ finalState.data = records.data ∧
      finalState.msb_first = false ∧ finalState.offset.val = (ProductionSignedRecord.wireBytes readings).length ∧
      finalState.data.val.drop finalState.offset.val = tail ∧
      (tail = [] → next finalState = ok (none, finalState)) := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (ProductionSignedRecord.wireBytes readings ++ tail) link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  obtain ⟨finalState, steps, data, order, count, suffix, exhausted⟩ :=
    ProductionSignedRecord.integer_stream_from_start readings tail (body.drop 1#usize) false source
  exact ⟨_, records, finalState, parsed, rfl, steps, data, order, count, suffix, exhausted⟩

#print axioms stream_from_wire

#print axioms from_wire
#print axioms truncated_from_wire

end ProductionWiredSignedRecord
