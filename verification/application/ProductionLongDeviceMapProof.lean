import ProductionApplicationEntry
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ProductionLongDeviceMap

def expected (byte : U8) : DeviceType :=
  match byte.val with
  | 0x00 => .Other
  | 0x01 => .OilMeter
  | 0x02 => .ElectricityMeter
  | 0x03 => .GasMeter
  | 0x04 => .HeatMeterReturn
  | 0x05 => .SteamMeter
  | 0x06 => .WarmWaterMeter
  | 0x07 => .WaterMeter
  | 0x08 => .HeatCostAllocator
  | 0x09 => .CompressedAir
  | 0x0A => .CoolingMeterReturn
  | 0x0B => .CoolingMeterFlow
  | 0x0C => .HeatMeterFlow
  | 0x0D => .CombinedHeatCoolingMeter
  | 0x0E => .BusSystemComponent
  | 0x0F => .UnknownDevice
  | 0x10 => .IrrigationWaterMeter
  | 0x11 => .WaterDataLogger
  | 0x12 => .GasDataLogger
  | 0x13 => .GasConverter
  | 0x14 => .CalorificValue
  | 0x15 => .HotWaterMeter
  | 0x16 => .ColdWaterMeter
  | 0x17 => .DualRegisterWaterMeter
  | 0x18 => .PressureMeter
  | 0x19 => .AdConverter
  | 0x1A => .SmokeDetector
  | 0x1B => .RoomSensor
  | 0x1C => .GasDetector
  | 0x20 => .ElectricityBreaker
  | 0x21 => .Valve
  | 0x25 => .CustomerUnit
  | 0x28 => .WasteWaterMeter
  | 0x29 => .Garbage
  | 0x2A => .ReservedCO2
  | 0x30 => .ServiceTool
  | 0x31 => .CommunicationController
  | 0x32 => .UnidirectionalRepeater
  | 0x33 => .BidirectionalRepeater
  | 0x36 => .RadioConverterSystemSide
  | 0x37 => .RadioConverterMeterSide
  | 0x38 => .BusConverterMeterSide
  | 0xFF => .Wildcard
  | code =>
    if code ≤ 0x1F then .ReservedSensor byte
    else if code ≤ 0x24 then .ReservedSwitch byte
    else if code ≤ 0x27 then .ReservedCustomer byte
    else if code ≤ 0x2F then .ReservedEnvironmental byte
    else if code ≤ 0x3F then .ReservedSystem byte
    else .Reserved byte

attribute [local cbv_eval] Aeneas.Std.bind_ok Aeneas.Std.Result.match.ok

private def asByte (code : Fin 256) : U8 :=
  U8.ofNat code.val (by change code.val ≤ 255; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem exhaustive (code : Fin 256) :
    DeviceType.Insts.CoreConvertFromU8.from (asByte code) = ok (expected (asByte code)) := by
  fin_cases code
  all_goals cbv

theorem exact_mapping (byte : U8) :
    DeviceType.Insts.CoreConvertFromU8.from byte = ok (expected byte) := by
  have checked := exhaustive ⟨byte.val, by scalar_tac⟩
  have asGiven : asByte ⟨byte.val, by scalar_tac⟩ = byte :=
    UScalar.eq_of_val_eq (by simp [asByte])
  simpa only [asGiven] using checked

def expectedOms (byte : U8) : OmsDeviceType :=
  match byte.val with
  | 0x1D => .CarbonMonoxideAlarm
  | 0x1E => .HeatAlarm
  | 0x1F => .SensorDevice
  | 0x30 | 0x34 | 0x35 | 0x39 | 0x3A | 0x3B | 0x3C | 0x3D | 0x3E | 0x3F =>
    .ReservedSystem byte
  | _ => .Base (expected byte)

def DecodesByte (byte : U8) : Prop :=
  U8.Insts.CoreConvertFromDeviceType.from (expected byte) = ok byte ∧
  (expected byte).oms_type = ok (expectedOms byte) ∧
  U8.Insts.CoreConvertFromOmsDeviceType.from (expectedOms byte) = ok byte

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem exact_interpretations (code : Fin 256) : DecodesByte (asByte code) := by
  fin_cases code
  all_goals
    unfold DecodesByte
    refine ⟨?_, ?_, ?_⟩ <;> cbv

theorem classification_and_round_trips (byte : U8) (device : DeviceType)
    (decoded : DeviceType.Insts.CoreConvertFromU8.from byte = ok device) :
    U8.Insts.CoreConvertFromDeviceType.from device = ok byte ∧
    device.oms_type = ok (expectedOms byte) ∧
    U8.Insts.CoreConvertFromOmsDeviceType.from (expectedOms byte) = ok byte := by
  rw [exact_mapping] at decoded
  have same : expected byte = device := by simpa using decoded
  subst device
  have checked := exact_interpretations ⟨byte.val, by scalar_tac⟩
  have asGiven : asByte ⟨byte.val, by scalar_tac⟩ = byte :=
    UScalar.eq_of_val_eq (by simp [asByte])
  simpa only [asGiven, DecodesByte] using checked

theorem legacy_assignments :
    DeviceType.Insts.CoreConvertFromU8.from 0x1D#u8 = ok (.ReservedSensor 0x1D#u8) ∧
    DeviceType.Insts.CoreConvertFromU8.from 0x1E#u8 = ok (.ReservedSensor 0x1E#u8) ∧
    DeviceType.Insts.CoreConvertFromU8.from 0x1F#u8 = ok (.ReservedSensor 0x1F#u8) ∧
    DeviceType.Insts.CoreConvertFromU8.from 0x30#u8 = ok .ServiceTool := by
  simp only [exact_mapping]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms exact_mapping
#print axioms classification_and_round_trips
#print axioms legacy_assignments

end ProductionLongDeviceMap
