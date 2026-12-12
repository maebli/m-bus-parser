import ProductionWirelessStrictAdmission
import ProductionWirelessLvarCompleteRunProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessCompleteRun

namespace ProductionWirelessParseAndTraverse

def Completes (run : Result (core.result.Result Packet MbusError)) : Prop :=
  ∃ result, run = ok result ∧ ∀ packet, result = .Ok packet → PacketRun packet

theorem raw (wire : Slice U8) (strict : Bool) :
    Completes (if strict then ProductionWirelessDispatch.strict wire else legacy wire) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_raw wire strict
  exact ⟨result, returned, fun packet accepted =>
    ProductionWirelessLvarCompleteRun.raw_from_wire wire strict packet (accepted ▸ returned)⟩

theorem crc_free (wire : Slice U8) : Completes (crcFree wire) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_crc_free wire
  exact ⟨result, returned, fun packet accepted =>
    ProductionWirelessLvarCompleteRun.crc_free_from_wire wire packet (accepted ▸ returned)⟩

theorem normalized (wire buffer : Slice U8) (strict : Bool) :
    Completes (normalizedApplication wire buffer strict) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_normalized wire buffer strict
  exact ⟨result, returned, fun packet accepted =>
    ProductionWirelessLvarCompleteRun.normalized_from_wire wire buffer strict packet (accepted ▸ returned)⟩

theorem public_entries (wire : Slice U8) :
    ∃ compatible required,
      MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from wire = ok compatible ∧
      MbusDataAWirelessFrame.parse_strict_wireless_afl wire = ok required ∧
      (∀ packet, compatible = .Ok packet → PacketRun packet) ∧
      (∀ packet, required = .Ok packet → compatible = .Ok packet ∧ PacketRun packet) ∧
      Completes (MbusDataAWirelessFrame.from_crc_free wire) ∧
      ∀ buffer strict, Completes (normalizedApplication wire buffer strict) := by
  obtain ⟨compatible, legacyResult, legacyRun⟩ := raw wire false
  obtain ⟨required, strictResult, strictRun⟩ := raw wire true
  refine ⟨compatible, required, legacyResult, strictResult, legacyRun, ?_, crc_free wire, normalized wire⟩
  intro packet accepted
  have same := ProductionWirelessStrictAdmission.raw wire packet (accepted ▸ strictResult)
  exact ⟨Result.ok_injective (legacyResult.symm.trans same), strictRun packet accepted⟩

#print axioms public_entries
#print axioms raw
#print axioms crc_free
#print axioms normalized

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``public_entries
  let unexpected := axioms.filter fun symbol => !standard.contains symbol
  unless unexpected.isEmpty do
    throwError "Unexpected wireless traversal axioms: {unexpected}"

end ProductionWirelessParseAndTraverse
