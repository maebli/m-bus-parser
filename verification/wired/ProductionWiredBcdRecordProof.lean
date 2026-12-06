import FixedDecimalOnWired
import ProductionWiredClearRecordsProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer data_record data_information variable_user_data m_bus_core
open ProductionWiredRoot ProductionRecordIterator

open ProductionFixedDecimalRecord

namespace ProductionWiredBcdRecord

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8) (function : Function) (address : Address)
    (width : Width) (field tail : List U8) (total : U64) (negative : Bool)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: width.dif :: code :: (field ++ tail)))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : ProductionSignedRecord.Eligible code) (sized : field.length = width.size.val)
    (digits : ProductionBcd.magnitude field.reverse = .Ok (total.val, negative)) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧
      next records ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
        ProductionSignedRecord.primaryHeaderAgrees width.dif code width.info record ∧ record.data.value = some (.Number (numberOf total negative)) ∧
        record.raw_bytes.val = width.dif :: code :: field ∧ after.offset.val = 2 + field.length ∧
        after.data = records.data ∧ after.msb_first = false ∧ after.data.val.drop after.offset.val = tail ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire wire strict control ci
    function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  refine ⟨_, records, parsed, rfl, rfl, rfl, ?_⟩
  simpa [records] using at_offset records width code field tail total negative (by simpa [records] using source)
    eligible sized (by simpa [records] using digits)

theorem invalid_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8) (function : Function) (address : Address)
    (width : Width) (field tail : List U8) (err : DataRecordError)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: width.dif :: code :: (field ++ tail)))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : ProductionSignedRecord.Eligible code) (sized : field.length = width.size.val)
    (invalid : ProductionBcd.magnitude field.reverse = .Err err) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧
      next records ⦃ fun (item, after) => item = some (.Err err) ∧ after.data = records.data ∧
        after.msb_first = false ∧ after.offset.val = 2 + field.length ∧ after.data.val.drop after.offset.val = tail ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire wire strict control ci
    function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  refine ⟨_, records, parsed, rfl, rfl, rfl, ?_⟩
  simpa [records] using invalid_at_offset records width code field tail err (by simpa [records] using source)
    eligible sized (by simpa [records] using invalid)

theorem truncated_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8) (function : Function) (address : Address)
    (width : Width) (field : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: width.dif :: code :: field))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : ProductionSignedRecord.Eligible code) (short : field.length < width.size.val) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      next records ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧ after.offset = after.data.len ∧
        after.data = records.data ∧ after.msb_first = false ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire wire strict control ci
    function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  exact ⟨_, records, parsed, rfl, truncated_at_offset records width code field (by simpa [records] using source) eligible short⟩

#print axioms truncated_from_wire
#print axioms invalid_from_wire
#print axioms from_wire

end ProductionWiredBcdRecord
