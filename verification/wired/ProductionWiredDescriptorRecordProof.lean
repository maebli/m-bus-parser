import ProductionWiredCompleteRunProof
import ProductionWiredTotalTraversalProof
import ProductionDescriptorRecordCoreOnWired

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer data_record data_information variable_user_data value_information
open ProductionRecordIterator ProductionMetadataIterator ProductionRecordCompleteRun ProductionWiredRoot

namespace ProductionWiredDescriptorRecord

export ProductionDescriptorRecord (parse_success ValueOutcome relabel_exact coding_of_metadata RecordValues)

abbrev at_offset := ProductionDescriptorRecord.at_offset ProductionWiredTotalTraversal.extent

abbrev value_at_offset := ProductionDescriptorRecord.value_at_offset ProductionWiredTotalTraversal.extent

theorem every_offset (input : Slice U8) (order : Bool) : RecordValues input order :=
  ProductionDescriptorRecord.every_offset ProductionWiredTotalTraversal.extent input order

theorem from_wire (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) :
    ProductionWiredCompleteRun.PacketRun packet ∧
      ∀ start, packet.data_records = some start → RecordValues start.data start.msb_first :=
  ⟨ProductionWiredTotalTraversal.from_wire wire strict packet parsed, fun start _ =>
    every_offset start.data start.msb_first⟩

#print axioms every_offset
#print axioms from_wire

end ProductionWiredDescriptorRecord
