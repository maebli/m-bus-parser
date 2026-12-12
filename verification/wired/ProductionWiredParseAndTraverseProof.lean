import ProductionWiredStrictAdmission
import ProductionWiredTotalTraversalProof

open m_bus_parser mbus_data Aeneas Aeneas.Std Result ProductionWiredRoot ProductionWiredCompleteRun

namespace ProductionWiredParseAndTraverse

theorem completes (wire : Slice U8) (strictAfl : Bool) :
    ∃ result, parse strictAfl wire = ok result ∧
      ∀ packet, result = .Ok packet → PacketRun packet := by
  obtain ⟨result, returned⟩ := ProductionWiredAllReturn.public_wired wire strictAfl
  refine ⟨result, returned, ?_⟩
  intro packet accepted
  exact ProductionWiredTotalTraversal.from_wire wire strictAfl packet (accepted ▸ returned)

theorem public_entries (wire : Slice U8) :
    ∃ compatible required,
      MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from wire = ok compatible ∧
      MbusDataAWiredFrame.parse_strict_wired_afl wire = ok required ∧
      (∀ packet, compatible = .Ok packet → PacketRun packet) ∧
      (∀ packet, required = .Ok packet → compatible = .Ok packet ∧ PacketRun packet) := by
  obtain ⟨compatible, legacyResult, legacyRun⟩ := completes wire false
  obtain ⟨required, strictResult, strictRun⟩ := completes wire true
  refine ⟨compatible, required, legacyResult, strictResult, legacyRun, ?_⟩
  intro packet accepted
  have same := ProductionWiredStrictAdmission.accepted wire packet (accepted ▸ strictResult)
  exact ⟨Result.ok_injective (legacyResult.symm.trans same), strictRun packet accepted⟩

#print axioms public_entries
#print axioms completes

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``public_entries
  let unexpected := axioms.filter fun symbol => !standard.contains symbol
  unless unexpected.isEmpty do
    throwError "Unexpected wired traversal axioms: {unexpected}"

end ProductionWiredParseAndTraverse
