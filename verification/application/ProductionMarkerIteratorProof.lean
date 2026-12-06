import WiredMarkerRecordProof
import WiredFullIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result WP
open m_bus_application_layer data_record ProductionRecordIterator

namespace ProductionMarkerIterator

theorem at_offset (before : DataRecords) (byte : U8) (tail : List U8)
    (bytes : before.data.val.drop before.offset.val = byte :: tail)
    (marker : ProductionMarkerRecord.Marker byte) :
    next before ⦃ result => ∃ record after,
      result = (some (.Ok record), after) ∧ record.data = ProductionMarkerRecord.field (before.data.drop before.offset) byte ∧
      record.data_record_header = ⟨ProductionMarkerRecord.raw byte, ProductionMarkerRecord.info byte⟩ ∧
      record.raw_bytes.val = (if byte = 127#u8 then [byte] else (before.data.drop before.offset).val) ∧
      after.data = before.data ∧ after.msb_first = before.msb_first ∧
      after.offset.val = (if byte = 127#u8 then before.offset.val + 1 else before.data.val.length) ⦄ := by
  let input := before.data.drop before.offset
  have inside : before.offset.val < before.data.val.length := by
    have size := congrArg List.length bytes
    simp only [List.length_drop, List.length_cons] at size
    omega
  have head : before.data.val[before.offset.val] = byte := by
    rw [List.drop_eq_getElem_cons inside] at bytes
    exact (List.cons.inj bytes).1
  have wire : input.val = byte :: tail := by simpa [input, Slice.drop, Slice.from_val] using bytes
  have decoded := ProductionMarkerRecord.marker_exact ProductionHeaderStd.split_exact input byte tail wire marker before.msb_first
  cases ran : DataRecord.parse input before.msb_first 0#usize with
  | div => simp [ran] at decoded
  | vis _ _ => simp [ran] at decoded
  | ret pair =>
    rw [ran, spec_ok] at decoded
    obtain ⟨record, rfl, value, header, rawBytes⟩ := decoded
    apply spec_mono (marker_forwards before inside byte head marker (.Ok record) record.raw_bytes.len ran)
    rintro ⟨item, after⟩ ⟨rfl, data, order, cursor⟩
    exact ⟨record, after, rfl, value, header, rawBytes, data, order, cursor⟩

#print axioms at_offset

end ProductionMarkerIterator
