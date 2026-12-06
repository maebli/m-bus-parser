import WiredRootAssembly

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionWiredFieldExtent

def FieldExtent (input : Slice U8) (result : core.result.Result Data DataRecordError) : Prop :=
  match result with
  | .Err _ => True
  | .Ok field => field.size.val ≤ input.val.length

def CodingExtent (kind : DataFieldCoding) : Prop :=
  ∀ (input : Slice U8) (order : Bool), kind.parse_with_order input order ⦃ FieldExtent input ⦄

end ProductionWiredFieldExtent
