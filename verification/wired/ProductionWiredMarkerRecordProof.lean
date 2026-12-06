import ProductionWiredClearRecordsProof
import WiredMarkerIteratorProof
import ProductionWiredRecordIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer data_record m_bus_core ProductionWiredRoot ProductionRecordIterator

open ProductionMarkerIterator

namespace ProductionWiredMarkerRecord

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci byte : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: byte :: tail))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (marker : ProductionMarkerRecord.Marker byte) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = byte :: tail ∧ next records ⦃ result => ∃ record after,
        result = (some (.Ok record), after) ∧ record.data = ProductionMarkerRecord.field records.data byte ∧
        record.data_record_header = ⟨ProductionMarkerRecord.raw byte, ProductionMarkerRecord.info byte⟩ ∧
        record.raw_bytes.val = (if byte = 127#u8 then [byte] else byte :: tail) ∧
        after.data = records.data ∧ after.msb_first = false ∧
        after.offset.val = (if byte = 127#u8 then 1 else records.data.val.length) ⦄ := by
  obtain ⟨frame, body, _, _, bytes, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (byte :: tail) link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  have checked := at_offset records byte tail (by simpa [records] using bytes) marker
  have same : records.data.drop records.offset = records.data := by
    apply Slice.ext
    simp [records, Slice.drop]
  exact ⟨_, records, parsed, rfl, bytes, by simpa [same, records, bytes] using checked⟩

theorem from_padded_wire (wire : Slice U8) (strict : Bool) (control ci byte : U8) (function : Function)
    (address : Address) (padding tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: (padding ++ byte :: tail)))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (codes : ∀ pad ∈ padding, ProductionWiredRecordIterator.skippedCode pad)
    (marker : ProductionMarkerRecord.Marker byte) :
    ∃ packet records offset, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = padding ++ byte :: tail ∧ offset.val = padding.length ∧
      next records ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
        record.data = ProductionMarkerRecord.field (records.data.drop offset) byte ∧
        record.data_record_header = ⟨ProductionMarkerRecord.raw byte, ProductionMarkerRecord.info byte⟩ ∧
        record.raw_bytes.val = (if byte = 127#u8 then [byte] else byte :: tail) ∧
        after.data = records.data ∧ after.msb_first = records.msb_first ∧
        after.offset.val = (if byte = 127#u8 then padding.length + 1 else records.data.val.length) ⦄ := by
  obtain ⟨packet, records, offset, parsed, selected, original, count, suffix, skipped⟩ :=
    ProductionWiredRecordIterator.prefix_from_wire wire strict control ci function address padding (byte :: tail) link plain codes
  refine ⟨packet, records, offset, parsed, selected, original, count, ?_⟩
  rw [skipped]
  have bytes : (records.data.drop offset).val = byte :: tail := by simpa [Slice.drop, Slice.from_val] using suffix
  simpa [count, bytes] using at_offset {records with offset} byte tail suffix marker

#print axioms from_padded_wire

#print axioms from_wire

end ProductionWiredMarkerRecord
