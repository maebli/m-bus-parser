import ProductionSensorTableProof

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.value_information

namespace ProductionSensorTable

def omsRow (code : Nat) : ValueLabel × List (UnitName × Int) × Int :=
  match code with
  | 0x01 => (.SubDeviceTypeList, [], 0)
  | 0x10 => (.CarbonDioxideConcentration, [(.PartsPerMillion, 1)], 0)
  | 0x11 => (.CarbonDioxideConcentration, [(.PartsPerMillion, 1)], 1)
  | 0x12 => (.CarbonMonoxideConcentration, [(.PartsPerMillion, 1)], 0)
  | 0x13 => (.CarbonMonoxideConcentration, [(.PartsPerMillion, 1)], 1)
  | 0x14 => (.VolatileOrganicCompoundConcentration, [(.PartsPerBillion, 1)], 0)
  | 0x15 => (.VolatileOrganicCompoundConcentration, [(.PartsPerBillion, 1)], 1)
  | 0x16 => (.VolatileOrganicCompoundConcentration, [(.Microgram, 1), (.Meter, -3)], 0)
  | 0x17 => (.ParticleMassConcentration, [(.Microgram, 1), (.Meter, -3)], 0)
  | 0x18 => (.Pm1MassConcentration, [(.Microgram, 1), (.Meter, -3)], 0)
  | 0x19 => (.Pm2_5MassConcentration, [(.Microgram, 1), (.Meter, -3)], 0)
  | 0x1A => (.Pm10MassConcentration, [(.Microgram, 1), (.Meter, -3)], 0)
  | 0x1B => (.ParticleCountConcentration, [(.Meter, -3)], 5)
  | 0x1C => (.Pm1CountConcentration, [(.Meter, -3)], 5)
  | 0x1D => (.Pm2_5CountConcentration, [(.Meter, -3)], 5)
  | 0x1E => (.Pm10CountConcentration, [(.Meter, -3)], 5)
  | 0x1F => (.Illuminance, [(.Lux, 1)], 0)
  | 0x20 => (.LuminousIntensity, [(.Candela, 1)], 0)
  | 0x21 => (.Irradiance, [(.Watt, 1), (.Meter, -2)], 0)
  | 0x22 => (.WindSpeed, [(.Meter, 1), (.Second, -1)], 0)
  | 0x23 => (.Rainfall, [(.Liter, 1), (.Millimeter, -2)], 0)
  | 0x24 => (.SoundLevel, [(.DecibelAWeighted, 1)], 0)
  | 0x25 => (.Turbidity, [(.FormazinNephelometricUnit, 1)], 0)
  | 0x27 => (.Acidity, [(.PH, 1)], -1)
  | 0x2C => (.RemovalCount, [], 0)
  | 0x2D => (.TestButtonOperationCount, [], 0)
  | 0x2E => (.AlarmCount, [], 0)
  | 0x2F => (.AlarmMuteOperationCount, [], 0)
  | 0x30 => (.ObstacleDetectionCount, [], 0)
  | 0x31 => (.SmokeEntryBlockageCount, [], 0)
  | 0x32 => (.SmokeChamberDefectCount, [], 0)
  | 0x33 => (.FailedSelfTestCount, [], 0)
  | 0x34 => (.SounderDefectCount, [], 0)
  | 0x38 => (.BatteryLevel, [(.Percent, 1)], 0)
  | 0x39 => (.SmokeChamberPollution, [(.Percent, 1)], 0)
  | 0x3A => (.Distance, [(.Millimeter, 1)], 0)
  | 0x3B => (.Distance, [(.Centimeter, 1)], 0)
  | 0x40 => (.PressureStatus, [], 0)
  | 0x41 => (.SmokeAlarmStatus, [], 0)
  | 0x42 => (.CarbonMonoxideAlarmStatus, [], 0)
  | 0x43 => (.HeatAlarmStatus, [], 0)
  | 0x44 => (.DoorWindowLockStatus, [], 0)
  | _ => legacyRow code

private theorem cast_byte (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac)

private theorem val_literal (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := rfl

private theorem mask_literal (bits : BitVec 8) :
    (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

private theorem sub_exact (a b : U8) (bound : b.val ≤ a.val) :
    a - b = ok (⟨BitVec.ofNat UScalarTy.U8.numBits (a.val - b.val)⟩ : U8) := by
  change UScalar.sub a b = _
  simp only [UScalar.sub, Nat.not_lt.mpr bound, ite_false]

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem oms_nested (selector : Option U8) :
    nested_main_vife_info selector ⦃ Agrees (omsRow (selectorCode selector)) ⦄ := by
  cases selector with
  | none =>
    simp [nested_main_vife_info, core.option.Option.map, lift, bind_ok, spec_ok, Agrees, selectorCode,
      omsRow, legacyRow, VifInfo.EMPTY, Array.make, Array.val_to_slice, Std.Array.empty]
  | some byte =>
    obtain ⟨⟨raw⟩⟩ := byte
    change Fin 256 at raw
    fin_cases raw
    all_goals
      simp +decide [nested_main_vife_info, core.option.Option.map,
        nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8,
        nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8.call_once, mask_literal, val_literal,
        oms_nested_vife_info, Isize.Insts.CoreConvertFromU8.from, cast_byte, UScalar.le_equiv, UScalar.lt_equiv,
        lift, bind_ok, spec_ok, Agrees, selectorCode, omsRow, legacyRow, VifInfo.EMPTY,
        Array.make, Array.val_to_slice, Std.Array.empty]
    all_goals
      simp +decide [sub_exact, val_literal, cast_byte, lift, bind_ok, spec_ok, Agrees, Array.val_to_slice]

theorem oms_main (first : U8) (bits : first.val % 128 = 125) (selector : Option U8) :
    proof_main_head (some first) selector ⦃ result =>
      match result with
      | .Ok row => Agrees (omsRow (selectorCode selector)) row
      | .Err _ => False ⦄ :=
  main_nested first bits selector _ (oms_nested selector)

set_option linter.unusedSimpArgs false in
theorem distance_units (first : U8) (nested : first.val % 128 = 125) (centimeters : Bool) :
    proof_main_head (some first) (some (if centimeters then 59#u8 else 58#u8)) ⦃ result =>
      match result with
      | .Ok info => Agrees (.Distance, [(if centimeters then .Centimeter else .Millimeter, 1)], 0) info
      | .Err _ => False ⦄ := by
  apply main_nested first nested
  have normalized58 : (58#u8 : U8) = ⟨58#8⟩ := rfl
  have normalized59 : (59#u8 : U8) = ⟨59#8⟩ := rfl
  have mask (bits : BitVec 8) : (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl
  cases centimeters <;>
    simp +decide [normalized58, normalized59, nested_main_vife_info, core.option.Option.map,
      nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8,
      nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8.call_once,
      mask, lift, bind_ok, spec_ok, oms_nested_vife_info, Agrees, VifInfo.EMPTY,
      Array.make, Array.val_to_slice, Std.Array.empty]

#print axioms distance_units

theorem oms_row_scale (code : Nat) : -1 ≤ (omsRow code).2.2 ∧ (omsRow code).2.2 ≤ 5 := by
  unfold omsRow
  split <;> try decide
  unfold legacyRow
  split <;> decide

theorem oms_nested_bounded (selector : Option U8) :
    nested_main_vife_info selector ⦃ row => (-1 ≤ row.scale.val ∧ row.scale.val ≤ 5) ∧
      row.offset.val = 0 ⦄ := by
  apply spec_mono (oms_nested selector)
  intro row checked
  obtain ⟨_, _, scale, offset⟩ := checked
  exact ⟨by rw [scale]; exact oms_row_scale _, offset⟩

#print axioms oms_nested
#print axioms oms_main
#print axioms oms_nested_bounded

end ProductionSensorTable
