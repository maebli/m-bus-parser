import ProductionWiredClearRecordsProof
import WiredRecordDifeErrorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer data_information data_record variable_user_data m_bus_core ProductionWiredRoot

open ProductionRecordDifeError

namespace ProductionWiredRecordError

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci head : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: head :: tail))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (ordinary : head.val % 16 ≠ 15)
    (extended : ProductionDib.continued head = true)
    (bad : 10 < extensionWidth tail ∨ tail.length < extensionWidth tail) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = head :: tail ∧ ProductionRecordIterator.next records =
        ok (some (.Err (extensionError tail)), { records with offset := records.data.len }) := by
  obtain ⟨frame, body, _, _, exactBytes, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (head :: tail) link plain
  exact ⟨_, ⟨0#usize, body.drop 1#usize, false⟩, parsed, rfl, exactBytes,
    first_error _ head tail exactBytes ordinary extended bad⟩

#print axioms from_wire

end ProductionWiredRecordError
