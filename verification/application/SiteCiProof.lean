import SiteCi
import OmsDirection
import OmsCiProfile
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result m_bus_oms_rules

namespace SiteCi

set_option maxRecDepth 4096 in
theorem direction (ci : U8) :
    layers.uplink_ci ci = ok (OmsDirection.table1 false true ci.val) := by
  obtain ⟨⟨n⟩⟩ := ci
  change Fin 256 at n
  fin_cases n <;> rfl

set_option maxRecDepth 4096 in
theorem listed (ci : U8) (observed : Option Bool) (returned : layers.uplink_ci ci = ok observed) :
    layers.transport.listed_ci ci observed = ok (OmsCiTable.table1.contains ci.val) := by
  rw [direction] at returned
  rw [← Result.ok_injective returned]
  obtain ⟨⟨n⟩⟩ := ci
  change Fin 256 at n
  fin_cases n <;> rfl

#print axioms direction
#print axioms listed

end SiteCi
