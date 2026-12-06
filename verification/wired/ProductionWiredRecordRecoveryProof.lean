import ProductionWiredDescriptorRecordProof
import ProductionRecordRecoveryCoreOnWired

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer data_record data_information variable_user_data
open ProductionRecordIterator ProductionMetadataIterator ProductionWiredRoot
open ProductionRecordCompleteRun (coding)

namespace ProductionWiredRecordRecovery

export ProductionRecordRecovery
  (recoveredLength field_error Failure Reading marker CursorOutcome MetadataOutcome every_offset_with_metadata failure_tail exhausted_after_error)

abbrev ordinary := ProductionRecordRecovery.ordinary ProductionWiredTotalTraversal.extent

abbrev every_offset := ProductionRecordRecovery.every_offset ProductionWiredTotalTraversal.extent

theorem from_wire (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) :
    ProductionWiredCompleteRun.PacketRun packet ∧
      ∀ start, packet.data_records = some start →
        ProductionWiredDescriptorRecord.RecordValues start.data start.msb_first ∧
          ∀ offset, next {start with offset} ⦃ MetadataOutcome {start with offset} ⦄ :=
  ⟨ProductionWiredTotalTraversal.from_wire wire strict packet parsed, fun start _ =>
    ⟨ProductionWiredDescriptorRecord.every_offset start.data start.msb_first,
      fun offset => every_offset_with_metadata ProductionWiredTotalTraversal.extent {start with offset}⟩⟩

theorem from_wire_prediction (rows : ProductionVifPrediction.HeadRows)
    (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) :
    ProductionWiredCompleteRun.PacketRun packet ∧
      ∀ start, packet.data_records = some start →
        ProductionWiredDescriptorRecord.RecordValues start.data start.msb_first ∧
          ∀ offset, next {start with offset} ⦃ ProductionRecordRecovery.PredictionOutcome rows {start with offset} ⦄ := by
  obtain ⟨traversal, records⟩ := from_wire wire strict packet parsed
  exact ⟨traversal, fun start selected => ⟨(records start selected).1,
    fun offset => ProductionRecordRecovery.every_offset_with_prediction ProductionWiredTotalTraversal.extent rows {start with offset}⟩⟩

theorem from_wire_primary (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) :
    ProductionWiredCompleteRun.PacketRun packet ∧
      ∀ start, packet.data_records = some start →
        ProductionWiredDescriptorRecord.RecordValues start.data start.msb_first ∧
          ∀ offset, next {start with offset} ⦃
            ProductionRecordRecovery.PredictionOutcome ProductionProcessedVifPrediction.primaryRows {start with offset} ⦄ :=
  from_wire_prediction ProductionProcessedVifPrediction.primaryRows wire strict packet parsed

#print axioms from_wire_primary
#print axioms from_wire_prediction
#print axioms every_offset
#print axioms from_wire

end ProductionWiredRecordRecovery
