import ProductionVariableFieldCoreProof
import ProductionIntegerPublicProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionVariableField

theorem parse_correct (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .VariableLength input header ⦃ outcome input.val (ProductionBcd.headerOrder header) ⦄  := by
  rw [ProductionBcd.public_order]
  exact ordered input _

#print axioms parse_correct

end ProductionVariableField
