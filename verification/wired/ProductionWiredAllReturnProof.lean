import ProductionWiredMessageReturnProof
import ProductionMessageClosureProof

open m_bus_parser Aeneas Aeneas.Std Result

namespace ProductionWiredAllReturn

export ProductionMessageClosure (message_returns)

theorem public_wired (wire : Slice U8) (strict : Bool) :
    ∃ result, ProductionWiredRoot.parse strict wire = ok result :=
  ProductionWiredMessageReturn.public_wired message_returns wire strict

theorem compatible (wire : Slice U8) :
    ∃ result, ProductionWiredRoot.legacy wire = ok result :=
  public_wired wire false

theorem strict_afl (wire : Slice U8) :
    ∃ result, ProductionWiredRoot.strict wire = ok result :=
  public_wired wire true

#print axioms public_wired

end ProductionWiredAllReturn
