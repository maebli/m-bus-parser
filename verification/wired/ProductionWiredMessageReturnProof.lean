import ProductionMessageReturnProof
import ProductionWiredEnvelopeReturnProof
import ProductionWiredAflFixedProof
import ProductionWiredAflCommandsProof
import Mathlib.Tactic.FinCases

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data m_bus_application_layer m_bus_core
open ProductionApplicationEntry ProductionWiredEnvelopeReturn

namespace ProductionWiredMessageReturn

theorem public_wired (messages : MessageReturns) (wire : Slice U8) (strict : Bool) :
    Returns (ProductionWiredRoot.parse strict wire) :=
  ProductionWiredEnvelopeReturn.public_wired (leaf_returns messages) wire strict

#print axioms public_wired

end ProductionWiredMessageReturn
