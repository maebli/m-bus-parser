import ProductionWiredCompleteRunProof
import ProductionWiredFixedFieldExtentProof
import ProductionWiredReal32ExtentProof
import ProductionWiredVariableIntegerExtentProof

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information ProductionWiredRoot ProductionWiredFieldExtent
open ProductionWiredCompleteRun

namespace ProductionWiredTotalTraversal

theorem extent (kind : DataFieldCoding) : CodingExtent kind := by
  apply ProductionWiredFixedFieldExtent.covered
  intro coding remaining
  cases coding <;> try contradiction
  · exact ProductionWiredReal32Extent.extent
  · exact ProductionWiredVariableIntegerExtent.extent

theorem from_wire (wire : Slice U8) (strict : Bool) (packet : Packet)
    (parsed : parse strict wire = ok (.Ok packet)) : PacketRun packet :=
  from_wire_of_extent extent wire strict packet parsed

theorem compatible_from_wire (wire : Slice U8) (packet : Packet)
    (parsed : legacy wire = ok (.Ok packet)) : PacketRun packet :=
  from_wire wire false packet parsed

theorem strict_afl_from_wire (wire : Slice U8) (packet : Packet)
    (parsed : strict wire = ok (.Ok packet)) : PacketRun packet :=
  from_wire wire true packet parsed

#print axioms extent
#print axioms from_wire

end ProductionWiredTotalTraversal
