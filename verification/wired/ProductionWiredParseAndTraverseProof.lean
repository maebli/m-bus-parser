import ProductionWiredAllReturnProof
import ProductionWiredTotalTraversalProof

open m_bus_parser Aeneas Aeneas.Std Result ProductionWiredRoot ProductionWiredCompleteRun

namespace ProductionWiredParseAndTraverse

theorem completes (wire : Slice U8) (strictAfl : Bool) :
    ∃ result, parse strictAfl wire = ok result ∧
      ∀ packet, result = .Ok packet → PacketRun packet := by
  obtain ⟨result, returned⟩ := ProductionWiredAllReturn.public_wired wire strictAfl
  refine ⟨result, returned, ?_⟩
  intro packet accepted
  exact ProductionWiredTotalTraversal.from_wire wire strictAfl packet (accepted ▸ returned)

#print axioms completes

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``completes
  let unexpected := axioms.filter fun symbol => !standard.contains symbol
  unless unexpected.isEmpty do
    throwError "Unexpected wired traversal axioms: {unexpected}"

end ProductionWiredParseAndTraverse
