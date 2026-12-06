import ProductionEnvelopeReturnProof
import ProductionWiredNestedEllProof
import WiredAflNestedProof
import ProductionCiRecognitionProof
import WiredTransportStatusProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open extended_link_layer ProductionWiredRoot ProductionApplicationEntry

namespace ProductionWiredEnvelopeReturn

theorem public_wired (leaf : LeafReturns) (wire : Slice U8) (strict : Bool) :
    Returns (parse strict wire) := by
  obtain ⟨decoded, _, ran⟩ := ProductionWiredStd.application_from_wire wire strict
  rw [ran]
  cases decoded with
  | Err error => exact ⟨_, rfl⟩
  | Ok frame =>
    cases source : payload frame with
    | none =>
      simp only [ProductionWiredApplication.assembled, assemble, source, bind_ok]
      exact ⟨_, rfl⟩
    | some body =>
      obtain ⟨value, returns⟩ := all_application_inputs leaf body strict
      rw [ProductionPublicDispatch.exact] at returns
      cases value <;> simp only [ProductionWiredApplication.assembled, assemble, source, returns, bind_ok] <;> exact ⟨_, rfl⟩

#print axioms public_wired
#print axioms all_application_inputs

end ProductionWiredEnvelopeReturn
