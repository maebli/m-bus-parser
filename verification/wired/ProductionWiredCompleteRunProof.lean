import ProductionWiredStdApplicationProof
import RecordCompleteRunOnWired

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer m_bus_application_layer.data_record m_bus_application_layer.data_information
open ProductionWiredRoot ProductionRecordIterator ProductionIteratorRun ProductionWiredFieldExtent
open ProductionRecordCompleteRun

namespace ProductionWiredCompleteRun

export ProductionRecordCompleteRun (OrdinaryReturns AcceptedHeaderReturns coding
  FieldStagesReturn field_stages_of_extent relabel_preserves_size accepted_header_of_fields
  ordinary_of_accepted_header)

private theorem selected_offset (block : UserDataBlock) (start : DataRecords)
    (selected : RootRecordSelection.selectedRecords block = some start) : start.offset = 0#usize := by
  cases block <;> simp [RootRecordSelection.selectedRecords] at selected
  · rw [← selected.2]
  · rw [← selected.2.2]
  · rw [← selected]

private theorem assembled_offset (strict : Bool) (decoded : core.result.Result wired_mbus_link_layer.WiredFrame m_bus_core.FrameError)
    (packet : Packet) (start : DataRecords)
    (returned : ProductionWiredApplication.assembled strict decoded = ok (.Ok packet))
    (selected : packet.data_records = some start) : start.offset = 0#usize := by
  cases decoded with
  | Err error => simp [ProductionWiredApplication.assembled] at returned
  | Ok frame =>
    cases bodyEq : payload frame with
    | none =>
      cases strict <;> simp [ProductionWiredApplication.assembled, assemble, bodyEq, require] at returned
      all_goals subst packet; simp at selected
    | some body =>
      cases decodedBody : ProductionApplicationEntry.outcome body strict with
      | div => simp [ProductionWiredApplication.assembled, assemble, bodyEq, decodedBody] at returned
      | vis e k => simp [ProductionWiredApplication.assembled, assemble, bodyEq, decodedBody] at returned
      | ret application =>
        cases application with
        | Err error =>
          cases strict <;> simp [ProductionWiredApplication.assembled, assemble, bodyEq, decodedBody, require] at returned
          subst packet
          simp at selected
        | Ok block =>
          cases strict <;> simp [ProductionWiredApplication.assembled, assemble, bodyEq, decodedBody, require] at returned
          all_goals subst packet; exact selected_offset block start selected

def PacketRun (packet : Packet) : Prop :=
    packet.data_records = none ∨ ∃ start items final,
      packet.data_records = some start ∧ start.offset = 0#usize ∧
      Run start items final ∧ final.data = start.data ∧ final.msb_first = start.msb_first ∧
      final.offset.val = start.data.val.length ∧ next final = ok (none, final) ∧
      items.length ≤ start.data.val.length ∧
      (∀ other ending, Run start other ending → other = items ∧ ending = final)

theorem from_wire (fields : FieldStagesReturn) (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) :
    PacketRun packet := by
  unfold PacketRun
  cases selected : packet.data_records with
  | none => exact Or.inl rfl
  | some start =>
    obtain ⟨decoded, _, assembled⟩ := ProductionWiredStd.application_from_wire wire strict
    have zero := assembled_offset strict decoded packet start (assembled.symm.trans parsed) selected
    obtain ⟨items, final, complete, bytes, order, cursor, terminal, count, unique⟩ :=
      run_from_start fields start zero
    exact Or.inr ⟨start, items, final, rfl, zero, complete, bytes, order, cursor, terminal, count, unique⟩

#print axioms relabel_preserves_size
theorem from_wire_of_extent (extent : ∀ kind, CodingExtent kind) (wire : Slice U8)
    (strict : Bool) (packet : Packet) (parsed : parse strict wire = ok (.Ok packet)) : PacketRun packet :=
  from_wire (field_stages_of_extent extent) wire strict packet parsed

#print axioms from_wire

end ProductionWiredCompleteRun
