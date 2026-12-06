import ProductionDirection
import OmsDirection
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result m_bus_application_layer

namespace ProductionCiDirection

def direction (byte : U8) : Result (core.result.Result Direction m_bus_application_layer.m_bus_core.ApplicationLayerError) := do
  let parsed ← ControlInformation.from byte
  match parsed with
  | .Ok ci => do
    let orientation ← Direction.Insts.CoreConvertFromControlInformation.from ci
    ok (.Ok orientation)
  | .Err error => ok (.Err error)

def expected (byte : U8) : core.result.Result Direction m_bus_application_layer.m_bus_core.ApplicationLayerError :=
  match OmsDirection.implemented Direction.MasterToSlave Direction.SlaveToMaster byte.val with
  | some orientation => .Ok orientation
  | none => .Err (.InvalidControlInformation byte)

set_option maxHeartbeats 4000000 in
theorem direction_correct (byte : U8) : direction byte = ok (expected byte) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  unfold direction
  fin_cases n <;> first
    | change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl
    | change (ok _ >>= _) = _; rw [bind_tc_ok]; change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl
    | change ((ok _ >>= _) >>= _) = _
      rw [bind_tc_ok, bind_tc_ok]
      change (ok _ >>= _) = _
      rw [bind_tc_ok]
      rfl

theorem table1_direction (byte : U8) (d : Direction)
    (row : OmsDirection.table1 .MasterToSlave .SlaveToMaster byte.val = some d) :
    direction byte = ok (.Ok d) := by
  rw [direction_correct]
  simp [expected, OmsDirection.implemented, row]

abbrev Metadata := application_message.ApplicationProtocol × Direction × U8

def metadata (byte : U8) : Result (Option Metadata) := do
  let parsed ← ControlInformation.from byte
  match parsed with
  | .Ok (.OmsApplication protocol orientation width) => ok (some (protocol, orientation, width))
  | _ => ok none

def table1Metadata (code : Nat) : Option Metadata :=
  let down := Direction.MasterToSlave
  let up := Direction.SlaveToMaster
  match code with
  | 0x53 => some (.ApplicationResetOrSelect, down, 12#u8)
  | 0x55 => some (.RequestSelectedApplication, down, 12#u8)
  | 0x56 => some (.RequestSelectedApplication, down, 4#u8)
  | 0x57 => some (.ApplicationResetOrSelect, down, 4#u8)
  | 0x5F => some (.TlsHandshake, down, 12#u8)
  | 0x62 => some (.ClockSet, down, 4#u8)
  | 0x66 => some (.SelectedApplication, up, 0#u8)
  | 0x67 => some (.SelectedApplication, up, 4#u8)
  | 0x68 => some (.SelectedApplication, up, 12#u8)
  | 0x87 => some (.NetworkManagement, up, 12#u8)
  | 0x88 => some (.NetworkManagement, up, 4#u8)
  | 0x92 => some (.NetworkManagement, down, 4#u8)
  | 0x93 => some (.TransportOnly, down, 4#u8)
  | 0x9E => some (.TlsHandshake, up, 4#u8)
  | 0x9F => some (.TlsHandshake, up, 12#u8)
  | 0xC0 => some (.ImageTransfer, down, 12#u8)
  | 0xC1 => some (.ImageTransfer, up, 4#u8)
  | 0xC2 => some (.ImageTransfer, up, 12#u8)
  | 0xC5 => some (.SecurityTransfer, up, 12#u8)
  | 0xC6 => some (.SecurityTransfer, down, 4#u8)
  | 0xC7 => some (.ImageTransfer, down, 4#u8)
  | _ => none

def generationFive := true

def profileMetadata (code : Nat) : Option Metadata :=
  if !generationFive && (code == 0x92 || code == 0x93) then none else table1Metadata code

set_option maxHeartbeats 2000000 in
theorem metadata_correct (byte : U8) : metadata byte = ok (profileMetadata byte.val) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  unfold metadata
  fin_cases n <;> first
    | change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl
    | change ((ok _ >>= _) >>= _) = _; rw [bind_tc_ok, bind_tc_ok]; rfl

theorem legacy_hash_direction (procedure : U8) :
    Direction.Insts.CoreConvertFromControlInformation.from (.HashProcedure procedure) =
      ok .MasterToSlave := rfl

#print axioms metadata_correct
#print axioms direction_correct
#print axioms table1_direction
#print axioms legacy_hash_direction

end ProductionCiDirection
