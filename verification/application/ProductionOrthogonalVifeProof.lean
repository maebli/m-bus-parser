import VifeCatalog
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer.value_information

namespace ProductionOrthogonalVife

def combinableLabel : Nat → ValueLabel
  | 0x01 => .AtPhaseL1
  | 0x02 => .AtPhaseL2
  | 0x03 => .AtPhaseL3
  | 0x04 => .AtNeutral
  | 0x05 => .BetweenPhasesL1L2
  | 0x06 => .BetweenPhasesL2L3
  | 0x07 => .BetweenPhasesL3L1
  | 0x08 => .AtQuadrant1
  | 0x09 => .AtQuadrant2
  | 0x0A => .AtQuadrant3
  | 0x0B => .AtQuadrant4
  | 0x0C => .DeltaBetweenImportAndExport
  | 0x0D => .AlternativeNonMetricUnits
  | 0x0E => .SecondarySensorMeasurement
  | 0x0F => .HigherResolutionRegister
  | 0x10 => .AccumulationOfAbsoluteValueBothPositiveAndNegativeContribution
  | 0x11 => .DataPresentedWithTypeC
  | 0x12 => .DataPresentedWithTypeD
  | 0x13 => .EndDate
  | 0x14 => .DirectionFromCommunicationPartnerToMeter
  | 0x15 => .DirectionFromMeterToCommunicationPartner
  | _ => .Reserved

def limitLabel : Nat → ValueLabel
  | 0 => .DurationOfFirstLowerLimitExceed
  | 1 => .DurationOfLastLowerLimitExceed
  | 2 => .DurationOfFirstUpperLimitExceed
  | 3 => .DurationOfLastUpperLimitExceed
  | 4 => .DurationOfFirst
  | _ => .DurationOfLast

def ordinaryLabels (code : Nat) : List ValueLabel :=
  if code ≤ 0x0F then [.ReservedForObjectActions]
  else if 0x15 ≤ code ∧ code ≤ 0x1C then [.RecordErrorCodes]
  else if 0x50 ≤ code ∧ code ≤ 0x67 then [limitLabel ((code - 0x50) / 4)]
  else if (0x20 ≤ code ∧ code ≤ 0x38) ∨ (0x70 ≤ code ∧ code ≤ 0x7B) ∨ code = 0x7D then []
  else
    [match code with
    | 0x12 => .Averaged
    | 0x13 => .InverseCompactProfile
    | 0x14 => .RelativeDeviation
    | 0x1D => .StandardConformDataContent
    | 0x1E => .CompactProfileWithRegisterNumbers
    | 0x1F => .CompactProfile
    | 0x39 => .StartDateOf
    | 0x3A => .VifContainsUncorrectedUnitOrValue
    | 0x3B => .AccumulationOnlyIfValueIsPositive
    | 0x3C => .AccumulationOnlyIfValueIsNegative
    | 0x3D => .NonMetricUnits
    | 0x3E => .ValueAtBaseConditions
    | 0x3F => .ObisDeclaration
    | 0x40 => .LowerLimitValue
    | 0x41 => .NumberOfExceedsOfLowerLimitValue
    | 0x42 => .DateOfBeginFirstLowerLimitExceed
    | 0x43 => .DateOfEndFirstLowerLimitExceed
    | 0x46 => .DateOfBeginLastLowerLimitExceed
    | 0x47 => .DateOfEndLastLowerLimitExceed
    | 0x48 => .UpperLimitValue
    | 0x49 => .NumberOfExceedsOfUpperLimitValue
    | 0x4A => .DateOfBeginFirstUpperLimitExceed
    | 0x4B => .DateOfEndFirstUpperLimitExceed
    | 0x4E => .DateOfBeginLastUpperLimitExceed
    | 0x4F => .DateOfEndLastUpperLimitExceed
    | 0x68 => .ValueDuringLowerValueExceed
    | 0x69 => .LeakageValues
    | 0x6A => .DateOfBeginFirst
    | 0x6B => .DateOfEndFirst
    | 0x6C => .ValueDuringUpperValueExceed
    | 0x6D => .OverflowValues
    | 0x6E => .DateOfBeginLast
    | 0x6F => .DateOfEndLast
    | 0x7E => .FutureValue
    | 0x7F => .NextVIFEAndDataOfThisBlockAreManufacturerSpecific
    | _ => .Reserved]

def durationUnit : Nat → UnitName
  | 0 => .Second
  | 1 => .Minute
  | 2 => .Hour
  | _ => .Day

def ordinaryUnits (code : Nat) : List m_bus_application_layer.value_information.Unit :=
  if 0x50 ≤ code ∧ code ≤ 0x67 then [⟨durationUnit (code % 4), 1#i32⟩]
  else match code with
    | 0x20 => [⟨.Second, (-1)#i32⟩]
    | 0x21 => [⟨.Minute, (-1)#i32⟩]
    | 0x22 => [⟨.Hour, (-1)#i32⟩]
    | 0x23 => [⟨.Day, (-1)#i32⟩]
    | 0x24 => [⟨.Week, (-1)#i32⟩]
    | 0x25 => [⟨.Month, (-1)#i32⟩]
    | 0x26 => [⟨.Year, (-1)#i32⟩]
    | 0x27 => [⟨.Revolution, (-1)#i32⟩]
    | 0x28 => [⟨.Increment, 1#i32⟩, ⟨.InputPulseOnChannel0, (-1)#i32⟩]
    | 0x29 => [⟨.Increment, 1#i32⟩, ⟨.InputPulseOnChannel1, (-1)#i32⟩]
    | 0x2A => [⟨.Increment, 1#i32⟩, ⟨.OutputPulseOnChannel0, (-1)#i32⟩]
    | 0x2B => [⟨.Increment, 1#i32⟩, ⟨.OutputPulseOnChannel1, (-1)#i32⟩]
    | 0x2C => [⟨.Liter, (-1)#i32⟩]
    | 0x2D => [⟨.Meter, (-3)#i32⟩]
    | 0x2E => [⟨.Kilogram, (-1)#i32⟩]
    | 0x2F => [⟨.Kelvin, (-1)#i32⟩]
    | 0x30 => [⟨.Watt, (-1)#i32⟩, ⟨.Hour, (-1)#i32⟩]
    | 0x31 => [⟨.Joul, (-1)#i32⟩]
    | 0x32 => [⟨.Watt, (-1)#i32⟩]
    | 0x33 => [⟨.Kelvin, (-1)#i32⟩, ⟨.Liter, (-1)#i32⟩]
    | 0x34 => [⟨.Volt, (-1)#i32⟩]
    | 0x35 => [⟨.Ampere, (-1)#i32⟩]
    | 0x36 => [⟨.Second, 1#i32⟩]
    | 0x37 => [⟨.Second, 1#i32⟩, ⟨.Volt, (-1)#i32⟩]
    | 0x38 => [⟨.Second, 1#i32⟩, ⟨.Ampere, (-1)#i32⟩]
    | _ => []

def predictedLabels (byte : U8) (combinable : Bool) : List ValueLabel :=
  if combinable then [combinableLabel (byte.val % 128)] else ordinaryLabels (byte.val % 128)

def predictedUnits (byte : U8) (combinable : Bool) : List m_bus_application_layer.value_information.Unit :=
  if combinable then [] else ordinaryUnits (byte.val % 128)

private theorem cast_byte (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac)

private theorem masked7 (byte : U8) : (byte &&& 7#u8).val = byte.val % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 3

private theorem masked3 (byte : U8) : (byte &&& 3#u8).val = byte.val % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 2

local macro "close_adjustment" : tactic => `(tactic| (
  repeat' split
  all_goals first
    | contradiction
    | (step
       all_goals first | exact ⟨rfl, rfl⟩ | (simp only [cast_byte, masked7, masked3]; scalar_tac))))

set_option maxHeartbeats 0 in
theorem exact (byte : U8) (combinable : Bool) :
    orthogonal_vife_info byte combinable ⦃ info =>
      info.labels.val = predictedLabels byte combinable ∧ info.units.val = predictedUnits byte combinable ⦄ := by
  cases combinable
  · simp only [orthogonal_vife_info, Bool.false_eq_true, ite_false, lift, bind_ok]
    split
    · unfold proof_orthogonal_row_0
      simp only [lift, bind_ok, VifInfo.EMPTY]
      obtain ⟨⟨n⟩⟩ := byte
      change Fin 256 at n
      fin_cases n <;> first | contradiction | (apply (spec_ok _).2; constructor <;> rfl)
    · split
      · unfold proof_orthogonal_row_1
        simp only [lift, bind_ok, VifInfo.EMPTY]
        obtain ⟨⟨n⟩⟩ := byte
        change Fin 256 at n
        fin_cases n <;> first | contradiction | (apply (spec_ok _).2; constructor <;> rfl)
      · split
        · unfold proof_orthogonal_row_2
          simp only [lift, bind_ok, VifInfo.EMPTY]
          obtain ⟨⟨n⟩⟩ := byte
          change Fin 256 at n
          fin_cases n <;> first | contradiction | (apply (spec_ok _).2; constructor <;> rfl)
        · unfold proof_orthogonal_row_3
          simp only [lift, bind_ok, VifInfo.EMPTY]
          obtain ⟨⟨n⟩⟩ := byte
          change Fin 256 at n
          fin_cases n <;>
            first
            | contradiction
            | (apply (spec_ok _).2; constructor <;> rfl)
            | close_adjustment
  · simp only [orthogonal_vife_info, ite_true, proof_combinable_row,
      lift, bind_ok, VifInfo.EMPTY]
    obtain ⟨⟨n⟩⟩ := byte
    change Fin 256 at n
    fin_cases n <;> apply (spec_ok _).2 <;> constructor <;> rfl

#print axioms exact

end ProductionOrthogonalVife
