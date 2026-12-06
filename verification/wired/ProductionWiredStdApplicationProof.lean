import ProductionWiredApplicationComposition
import ProductionWiredStdProof

open Aeneas Aeneas.Std Result m_bus_parser
open ProductionWiredRoot

namespace ProductionWiredStd

private theorem first : ProductionWiredApplication.FirstLaw := fun _ => rfl

private theorem marker : ProductionWiredApplication.AuthMarkerLaw := by
  intro data
  unfold ProductionApplicationEntry.AuthMarkerLaw
  cases data.val.head? with
  | none => simp [m_bus_parser.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
  | some byte => simp [m_bus_parser.core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem application_from_wire (data : Slice U8) (strict : Bool) :
    ∃ decoded, (ProductionWired.predict data.val).agrees decoded ∧
      parse strict data = ProductionWiredApplication.assembled strict decoded :=
  ProductionWiredApplication.from_wire data strict slice_fold first marker rfl

#print axioms application_from_wire

end ProductionWiredStd
