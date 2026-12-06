import ProductionWiredVariableFieldExtentProof
import VariableIntegerBodyOnWired

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information
open ProductionWiredFieldExtent ProductionWiredVariableFieldExtent

namespace ProductionWiredVariableIntegerExtent

theorem integer : VariableIntegerExtent := by
  intro input width order bound
  apply spec_mono (ProductionIntegerPublic.variable_body input width order bound)
  intro result checked
  cases result with
  | Err _ => trivial
  | Ok field =>
    unfold ProductionIntegerPublic.agrees at checked
    split at checked
    · simpa [FieldExtent, checked.1] using (show width.val + 1 ≤ input.val.length by assumption)
    · contradiction

theorem extent : CodingExtent .VariableLength :=
  extent_of_integer integer

#print axioms extent

end ProductionWiredVariableIntegerExtent
