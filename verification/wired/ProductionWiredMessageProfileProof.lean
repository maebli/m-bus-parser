import ProductionWiredMessageExactProof

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer application_message
open ProductionApplicationEntry ProductionWiredMessageExact

namespace ProductionWiredMessageProfile

def omsGenerationFive : Bool := false

def control92 : ControlInformation :=
  if omsGenerationFive then .OmsApplication .NetworkManagement .MasterToSlave 4#u8
  else .HashProcedure 2#u8

def control93 : ControlInformation :=
  if omsGenerationFive then .OmsApplication .TransportOnly .MasterToSlave 4#u8
  else .HashProcedure 3#u8

macro "finish_profile_control" : tactic =>
  `(tactic| (change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl))

theorem controls_at_least_five (data : Slice U8) (long : 5#usize ≤ data.len) :
    controlOutcome data 0x92#u8 = ok (.Ok control92) ∧
      controlOutcome data 0x93#u8 = ok (.Ok control93) := by
  have bound : ¬ data.len < 5#usize := not_lt_of_ge long
  constructor
  · change (if data.len < 5#usize then ok (.Ok (.HashProcedure 2#u8))
      else ControlInformation.from 0x92#u8) = _
    simp only [bound, ↓reduceIte]
    finish_profile_control
  · change (if data.len < 5#usize then ok (.Ok (.HashProcedure 3#u8))
      else ControlInformation.from 0x93#u8) = _
    simp only [bound, ↓reduceIte]
    finish_profile_control

theorem routes :
    protocolRoute control92 = some (if omsGenerationFive then (.NetworkManagement, 4#u8)
      else (.LegacyHashProcedure 2#u8, 0#u8)) ∧
    protocolRoute control93 = some (if omsGenerationFive then (.TransportOnly, 4#u8)
      else (.LegacyHashProcedure 3#u8, 0#u8)) :=
  ⟨rfl, rfl⟩

#print axioms controls_at_least_five
#print axioms routes

end ProductionWiredMessageProfile
