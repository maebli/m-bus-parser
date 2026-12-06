import ProductionWiredClearRecordsProof
import WiredFullIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer
open m_bus_application_layer m_bus_core ProductionWiredRoot ProductionRecordIterator

namespace ProductionWiredRecordBounds

inductive Yields : DataRecords → List Item → DataRecords → Prop where
  | empty (records) : Yields records [] records
  | cons (first : next records = ok (some item, after)) (rest : Yields after items finalState) :
      Yields records (item :: items) finalState

theorem stream_bound {records after : DataRecords} {items : List Item}
    (steps : Yields records items after) (inside : records.offset.val ≤ records.data.val.length) :
    after.data = records.data ∧ after.msb_first = records.msb_first ∧
      records.offset.val + items.length ≤ after.offset.val ∧ after.offset.val ≤ records.data.val.length := by
  induction steps with
  | empty => exact ⟨rfl, rfl, by simp, inside⟩
  | cons first _ ih =>
    obtain ⟨bytes, order, _, bound, progress⟩ := next_return_bounds _ _ _ inside first
    obtain ⟨bytes', order', count, endBound⟩ := ih (by simpa [bytes] using bound)
    refine ⟨bytes'.trans bytes, order'.trans order, ?_, by simpa [bytes] using endBound⟩
    simp only [List.length_cons]
    dsimp at progress
    omega

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: bytes))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = bytes ∧ records.offset = 0#usize ∧ records.msb_first = false ∧
      (∀ item after, next records = ok (item, after) → ReturnBounds records after item) ∧
      (∀ items after, Yields records items after → items.length ≤ after.offset.val ∧ after.offset.val ≤ bytes.length) := by
  obtain ⟨frame, body, _, _, exactBytes, parsed⟩ :=
    ProductionWiredClearRecords.from_wire wire strict control ci function address bytes link plain
  refine ⟨_, ⟨0#usize, body.drop 1#usize, false⟩, parsed, rfl, exactBytes, rfl, rfl, ?_, ?_⟩
  · intro item after returned
    exact next_return_bounds _ after item (by simp) returned
  · intro items after steps
    obtain ⟨_, _, count, bound⟩ := stream_bound steps (by simp)
    exact ⟨by simpa using count, by simpa [exactBytes] using bound⟩

#print axioms from_wire

end ProductionWiredRecordBounds
