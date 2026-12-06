import ProductionFormatRawTotalProof
import ProductionRecordHeaderTotalProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record
open m_bus_application_layer.value_information

namespace ProductionDescriptors

export ProductionRecordHeaderTotal (metadata_returns)

theorem format_read_returns (ascii : ProductionVifWire.AsciiLaw) (input : Slice U8) :
    ∃ outcome, read_descriptor input = ok outcome :=
  read_returns_of_metadata ascii input (metadata_returns input)

theorem format_next_returns (ascii : ProductionVifWire.AsciiLaw) (cursor : FormatRecords) :
    ∃ outcome, projectedNext cursor = ok outcome :=
  projected_returns_of_metadata ascii cursor (fun _ => metadata_returns cursor.remaining)

#print axioms metadata_returns
#print axioms format_read_returns
#print axioms format_next_returns

end ProductionDescriptors
