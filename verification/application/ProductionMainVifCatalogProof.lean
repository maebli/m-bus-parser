import RowInfoOnWire
import ProductionSensorTableProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionPrimaryVif (rowInfo rowInfo_eq)

namespace ProductionMainVif

abbrev Metadata := List ValueLabel × List value_information.Unit × Int

private def one (symbol : UnitName) : value_information.Unit := ⟨symbol, 1#i32⟩

private def per (symbol : UnitName) : value_information.Unit := ⟨symbol, (-1)#i32⟩

private def label (kind : ValueLabel) : Metadata := ([kind], [], 0)

private def measure (kind : ValueLabel) (unit : UnitName) : Metadata := ([kind], [one unit], 0)

private def calendarUnit (index : Nat) : UnitName :=
  match index with
  | 0 => .Second
  | 1 => .Minute
  | 2 => .Hour
  | 3 => .Day
  | 4 => .Month
  | _ => .Year

def ordinary (code : Nat) : Metadata :=
  if code < 8 then
    ([if code < 4 then .Credit else .Debit], [one .LocalMoneyCurrency], (code % 4 : Int) - 3)
  else if 36 ≤ code ∧ code ≤ 41 then measure .StorageInterval (calendarUnit (code - 36))
  else if 49 ≤ code ∧ code ≤ 51 then measure .DurationOfTariff (calendarUnit (code - 48))
  else if 52 ≤ code ∧ code ≤ 57 then measure .PeriodOfTariff (calendarUnit (code - 52))
  else if 60 ≤ code ∧ code ≤ 63 then measure .PeriodOfNormalDataTransmission (calendarUnit (code - 60))
  else if 64 ≤ code ∧ code ≤ 79 then ([.Voltage], [one .Volt], (code % 16 : Int) - 9)
  else if 80 ≤ code ∧ code ≤ 95 then ([.Current], [one .Ampere], (code % 16 : Int) - 12)
  else if 104 ≤ code ∧ code ≤ 107 then
    measure .DurationSinceLastCumulation (calendarUnit (code - 102))
  else if 108 ≤ code ∧ code ≤ 111 then measure .OperatingTimeBattery (calendarUnit (code - 106))
  else
    match code with
    | 8 => label .UniqueMessageIdentificationOrAccessNumber
    | 9 => label .DeviceType
    | 10 => label .Manufacturer
    | 11 => label .ParameterSetIdentification
    | 12 => label .ModelOrVersion
    | 13 => label .HardwareVersion
    | 14 => label .MetrologyFirmwareVersion
    | 15 => label .OtherSoftwareVersion
    | 16 => label .CustomerLocation
    | 17 => label .Customer
    | 18 => label .AccessCodeUser
    | 19 => label .AccessCodeOperator
    | 20 => label .AccessCodeSystemOperator
    | 21 => label .AccessCodeDeveloper
    | 22 => label .Password
    | 23 => label .ErrorFlags
    | 24 => label .ErrorMask
    | 25 => label .SecurityKey
    | 26 => ([.DigitalOutput, .Binary], [], 0)
    | 27 => ([.DigitalInput, .Binary], [], 0)
    | 28 => ([.BaudRate], [one .Symbol, per .Second], 0)
    | 29 => measure .ResponseDelayTime .BitTime
    | 30 => label .Retry
    | 31 => label .RemoteControl
    | 32 => label .FirstStorageForCycleStorage
    | 33 => label .LastStorageForCycleStorage
    | 34 => label .SizeOfStorageBlock
    | 35 => label .DescriptionOfTariffAndSubunit
    | 48 => label .StartOfTariff
    | 58 => label .Dimensionless
    | 59 => label .DataContainerForWmbusProtocol
    | 96 => label .ResetCounter
    | 97 => label .CumulationCounter
    | 98 => label .ControlSignal
    | 99 => label .DayOfWeek
    | 100 => label .WeekNumber
    | 101 => label .TimePointOfDayChange
    | 102 => label .StateOfParameterActivation
    | 103 => label .SpecialSupplierInformation
    | 112 => measure .DateAndTimeOfBatteryChange .Second
    | 113 => measure .RFPowerLevel .DecibelMilliWatt
    | 114 => label .DaylightSavingBeginningEndingDeviation
    | 115 => label .ListeningWindowManagementData
    | 116 => measure .RemainingBatteryLifeTime .Day
    | 117 => label .NumberOfTimesTheMeterWasStopped
    | 118 => label .DataContainerForManufacturerSpecificProtocol
    | _ => label .Reserved

private def agrees (metadata : Metadata) (info : VifInfo) : Prop :=
  (info.labels.val, info.units.val, info.scale.val) = metadata ∧ info.offset.val = 0

private theorem cast_u8 (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  have h : (byte.val : Int) ≤ IScalar.max .Isize := by scalar_tac
  exact (spec_ok (UScalar.hcast .Isize byte)).mp (UScalar.hcast_inBounds_spec .Isize byte h)

private theorem val_literal (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := rfl

private theorem mask_literal (left right : BitVec 8) :
    (⟨left⟩ : U8) &&& (⟨right⟩ : U8) = ⟨left &&& right⟩ := rfl

private theorem mask_mod (byte : U8) (bits : Nat) (small : bits < 8) :
    byte &&& ⟨BitVec.ofNat 8 (2 ^ bits - 1)⟩ = ⟨BitVec.ofNat 8 (byte.val % 2 ^ bits)⟩ := by
  apply UScalar.eq_of_val_eq
  change (byte.val &&& ((2 ^ bits - 1) % 256)) = (byte.val % 2 ^ bits) % 256
  have cap : 2 ^ bits ≤ 256 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt small)
  have maskBound : 2 ^ bits - 1 < 256 := by omega
  have resultBound : byte.val % 2 ^ bits < 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos bits)) cap
  rw [Nat.mod_eq_of_lt maskBound, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt resultBound]

private theorem shift_scalar (byte : U8) (shift : Isize) (nonnegative : 0 ≤ shift.val)
    (bounded : shift.val ≤ 12) :
    (UScalar.hcast .Isize byte) - shift ⦃ result => result.val = (byte.val : Int) - shift.val ⦄ := by
  have width : byte.val < 256 := by scalar_tac
  have bottom : IScalar.min .Isize ≤ (-12 : Int) := by scalar_tac
  have top : (255 : Int) ≤ IScalar.max .Isize := by scalar_tac
  exact spec_mono (IScalar.sub_spec (by rw [cast_u8]; omega) (by rw [cast_u8]; omega))
    (fun result h => by simpa only [cast_u8] using h)

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem ordinary_agrees (first : U8) (second : Option U8) (nonNested : first.val % 128 ≠ 125) :
    proof_main_head (some first) second ⦃ result =>
      match result with
      | .Ok info => agrees (ordinary (first.val % 128)) info
      | .Err _ => False ⦄ := by
  have mainMask := mask_mod first 7 (by decide)
  have lowTwo := mask_mod first 2 (by decide)
  have lowFour := mask_mod first 4 (by decide)
  obtain ⟨⟨raw⟩⟩ := first
  change Fin 256 at raw
  fin_cases raw
  all_goals simp +decide [val_literal] at nonNested
  all_goals
    simp only [proof_main_head, lift, bind_ok, mainMask, UScalar.lt_equiv, val_literal]
    simp +decide
    first
    | unfold proof_main_head_0
    | unfold proof_main_head_1
    | unfold proof_main_head_2
    | unfold proof_main_head_3
  all_goals
    simp +decide [lift, bind_ok, UScalar.lt_equiv, UScalar.le_equiv, mainMask, lowTwo, lowFour, val_literal,
      VifInfo.EMPTY, Array.val_to_slice, Array.make_val, spec_ok]
  all_goals
    first
    | (simp +decide [spec_ok, agrees, ordinary, label, measure, calendarUnit, one, per,
         VifInfo.EMPTY, Array.val_to_slice, Array.make_val] <;> done)
    | (split <;> simp_all +decide [spec_ok, agrees, ordinary, label, measure, calendarUnit, one, per,
         VifInfo.EMPTY, Array.val_to_slice, Array.make_val, UScalar.eq_equiv, val_literal] <;> done)
    | (apply spec_bind (shift_scalar _ _ (by scalar_tac) (by scalar_tac))
       intro actual h
       simp +decide [spec_ok, agrees, ordinary, label, measure, calendarUnit, one, per, h,
         val_literal, VifInfo.EMPTY, Array.val_to_slice, Array.make_val])

abbrev SensorRow := ValueLabel × List (UnitName × Int) × Int
abbrev SensorRows := Nat → SensorRow

private def unitFromPair (entry : UnitName × Int) : value_information.Unit :=
  ⟨entry.1, ⟨BitVec.ofInt 32 entry.2⟩⟩

private def sensorMetadata (row : SensorRow) : Metadata :=
  ([row.1], row.2.1.map unitFromPair, row.2.2)

private theorem sensor_agrees (row : SensorRow) (decoded : VifInfo)
    (exact : ProductionSensorTable.Agrees row decoded) :
    agrees (sensorMetadata row) decoded := by
  obtain ⟨labels, units, scale, offset⟩ := exact
  have identity : ∀ unit : value_information.Unit, unitFromPair (unit.name, unit.exponent.val) = unit := by
    rintro ⟨unit, ⟨exponent⟩⟩
    simp [unitFromPair, I32.BitVec_ofInt_val]
  have rawUnits : decoded.units.val = row.2.1.map unitFromPair := by
    rw [← units, List.map_map]
    exact (List.map_congr_left (fun unit _ => identity unit)).trans (List.map_id decoded.units.val) |>.symm
  exact ⟨by simp [sensorMetadata, labels, rawUnits, scale], offset⟩

def expected (rows : SensorRows) (first second : Option U8) :
    core.result.Result VifInfo DataInformationError :=
  .Ok (match first with
    | none => VifInfo.EMPTY
    | some byte =>
      let code := byte.val % 128
      if code = 125 then rowInfo (sensorMetadata (rows (ProductionSensorTable.selectorCode second)))
      else rowInfo (ordinary code))

abbrev NestedExact (rows : SensorRows) : Prop :=
  ∀ selector, nested_main_vife_info selector ⦃
    ProductionSensorTable.Agrees (rows (ProductionSensorTable.selectorCode selector)) ⦄

private theorem upgrade (run : Result (core.result.Result VifInfo DataInformationError))
    (metadata : Metadata)
    (law : run ⦃ result => match result with
      | .Ok info => agrees metadata info
      | .Err _ => False ⦄) :
    run = ok (.Ok (rowInfo metadata)) := by
  cases h : run with
  | ret result =>
    rw [h, spec_ok] at law
    cases result with
    | Err _ => exact False.elim law
    | Ok info => rw [rowInfo_eq info _ law.1 law.2]
  | div => simp [h] at law
  | vis error next => rw [h, spec_vis] at law; exact law.elim

theorem first_second (rows : SensorRows) (nested : NestedExact rows) (first second : Option U8) :
    proof_main_head first second = ok (expected rows first second) := by
  cases first with
  | none => simp [proof_main_head, expected]
  | some byte =>
    by_cases selected : byte.val % 128 = 125
    · simp only [expected, selected, ite_true]
      apply upgrade
      apply spec_mono (ProductionSensorTable.main_nested byte selected second _ (nested second))
      intro result checked
      cases result with
      | Err _ => exact checked
      | Ok info => exact sensor_agrees _ info checked
    · simp only [expected, selected, ite_false]
      exact upgrade _ _ (ordinary_agrees byte second selected)

#print axioms first_second
#print axioms ordinary_agrees

end ProductionMainVif
