import ProductionVariableFieldProof
import ProductionFieldsCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionFields

theorem parse_correct (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader) :
    coding.parse input header ⦃ outcome coding input (ProductionBcd.headerOrder header) ⦄ := by
  rw [ProductionBcd.public_order]
  exact ordered coding input _

#print axioms parse_correct

end ProductionFields
