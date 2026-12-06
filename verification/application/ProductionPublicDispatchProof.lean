import ProductionApplicationEntryProof

open Aeneas Aeneas.Std Result m_bus_application_layer
open ProductionApplicationEntry

namespace ProductionPublicDispatch

theorem first_byte (data : Slice U8) : FirstLaw data := rfl

theorem authentication_marker (data : Slice U8) : AuthMarkerLaw data := by
  unfold AuthMarkerLaw
  cases data.val.head? with
  | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
  | some byte => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]

theorem exact (data : Slice U8) (strict : Bool) :
    UserDataBlock.parse data strict = outcome data strict :=
  parser_exact data strict (first_byte data) (authentication_marker data)

#print axioms authentication_marker
#print axioms exact

end ProductionPublicDispatch
