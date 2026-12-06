import ProductionWiredClearRecordsProof
import WiredRecordCursorProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer
open m_bus_application_layer m_bus_core ProductionWiredRoot

namespace ProductionWiredRecordIterator

def skippedCode (byte : U8) : Prop :=
  byte ∈ [0x2f#u8, 0x3f#u8, 0x4f#u8, 0x5f#u8, 0x6f#u8, 0x8f#u8, 0x9f#u8,
    0xaf#u8, 0xbf#u8, 0xcf#u8, 0xdf#u8, 0xef#u8, 0xff#u8]

theorem skipped {byte : U8} (code : skippedCode byte) : ProductionRecordIterator.Skipped byte := by
  simp only [skippedCode, List.mem_cons, List.not_mem_nil, or_false] at code
  rcases code with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, by first | exact Or.inl rfl | exact Or.inr rfl⟩

theorem prefix_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (padding bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: (padding ++ bytes)))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (codes : ∀ byte ∈ padding, skippedCode byte) :
    ∃ packet records offset, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = padding ++ bytes ∧ offset.val = padding.length ∧
      records.data.val.drop offset.val = bytes ∧
      ProductionRecordIterator.next records = ProductionRecordIterator.next { records with offset } := by
  obtain ⟨frame, body, _, _, wireBytes, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (padding ++ bytes) link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  obtain ⟨offset, count, _, suffix, next⟩ := ProductionRecordIterator.skip_prefix padding bytes records
    (by simp [records]) (by simpa [records] using wireBytes) (fun byte member => skipped (codes byte member))
  exact ⟨_, records, offset, parsed, rfl, wireBytes, by simpa [records] using count, suffix, next⟩

#print axioms prefix_from_wire

theorem exhausted_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: bytes))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (padding : ∀ byte ∈ bytes, skippedCode byte) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.data.val = bytes ∧ records.msb_first = false ∧
      ProductionRecordIterator.next records = ok (none, { records with offset := records.data.len }) := by
  obtain ⟨frame, body, _, _, exactBytes, parsed⟩ :=
    ProductionWiredClearRecords.from_wire wire strict control ci function address bytes link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  refine ⟨_, records, parsed, rfl, rfl, exactBytes, rfl, ProductionRecordIterator.skip_to_end records (by simp [records]) ?_⟩
  simpa [records, exactBytes] using fun byte member => skipped (padding byte member)

#print axioms exhausted_from_wire

end ProductionWiredRecordIterator
