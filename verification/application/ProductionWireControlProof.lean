import WiredProductionApplicationEntryProof
import Mathlib.Tactic.FinCases

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core
open application_message

namespace ProductionWireControl

def generationFive := false

def selected (gen5 : Bool) (code : Nat) : Option ControlInformation :=
  match code with
  | 0x50 => some .ResetAtApplicationLevel
  | 0x51 => some .SendData
  | 0x52 => some .SelectSlave
  | 0x53 => some (.OmsApplication .ApplicationResetOrSelect .MasterToSlave 12#u8)
  | 0x54 => some .RequestSelectedApplication
  | 0x55 => some (.OmsApplication .RequestSelectedApplication .MasterToSlave 12#u8)
  | 0x56 => some (.OmsApplication .RequestSelectedApplication .MasterToSlave 4#u8)
  | 0x57 => some (.OmsApplication .ApplicationResetOrSelect .MasterToSlave 4#u8)
  | 0x5A => some .DataSentWithShortTransportLayer
  | 0x5B => some .DataSentWithLongTransportLayer
  | 0x5C => some .SynchronizeSlave
  | 0x5F => some (.OmsApplication .TlsHandshake .MasterToSlave 12#u8)
  | 0x60 => some .CosemDataWithLongTransportLayer
  | 0x61 => some .CosemDataWithShortTransportLayer
  | 0x62 => some (.OmsApplication .ClockSet .MasterToSlave 4#u8)
  | 0x64 => some .ObisDataReservedLongTransportLayer
  | 0x65 => some .ObisDataReservedShortTransportLayer
  | 0x66 => some (.OmsApplication .SelectedApplication .SlaveToMaster 0#u8)
  | 0x67 => some (.OmsApplication .SelectedApplication .SlaveToMaster 4#u8)
  | 0x68 => some (.OmsApplication .SelectedApplication .SlaveToMaster 12#u8)
  | 0x69 => some .ApplicationLayerFormatFrameNoTransport
  | 0x6A => some .ApplicationLayerFormatFrameShortTransport
  | 0x6B => some .ApplicationLayerFormatFrameLongTransport
  | 0x6C => some .ClockSyncAbsolute
  | 0x6D => some .ClockSyncRelative
  | 0x6E => some .ApplicationErrorShortTransport
  | 0x6F => some .ApplicationErrorLongTransport
  | 0x70 => some .SendErrorStatus
  | 0x71 => some .SendAlarmStatus
  | 0x72 => some (.ResponseWithVariableDataStructure false)
  | 0x73 | 0x77 => some .ResponseWithFixedDataStructure
  | 0x74 => some .AlarmShortTransport
  | 0x75 => some .AlarmLongTransport
  | 0x76 => some (.ResponseWithVariableDataStructure true)
  | 0x78 => some .ApplicationLayerNoTransport
  | 0x79 => some .ApplicationLayerCompactFrameNoTransport
  | 0x7A => some .ApplicationLayerShortTransport
  | 0x7B => some .ApplicationLayerCompactFrameShortTransport
  | 0x7C => some .CosemApplicationLayerLongTransport
  | 0x7D => some .CosemApplicationLayerShortTransport
  | 0x7E => some .ObisApplicationLayerReservedLongTransport
  | 0x7F => some .ObisApplicationLayerReservedShortTransport
  | 0x80 => some .TransportLayerLongReadoutToMeter
  | 0x81 => some .NetworkLayerData
  | 0x82 => some .FutureUse
  | 0x83 => some .NetworkManagementApplication
  | 0x84 => some .TransportLayerCompactFrame
  | 0x85 => some .TransportLayerFormatFrame
  | 0x87 => some (.OmsApplication .NetworkManagement .SlaveToMaster 12#u8)
  | 0x88 => some (.OmsApplication .NetworkManagement .SlaveToMaster 4#u8)
  | 0x89 => some .NetworkManagementDataReserved
  | 0x8A => some .TransportLayerShortMeterToReadout
  | 0x8B => some .TransportLayerLongMeterToReadout
  | 0x8C => some .ExtendedLinkLayerI
  | 0x8D => some .ExtendedLinkLayerII
  | 0x8E => some .ExtendedLinkLayerIII
  | 0x92 => some (if gen5 then .OmsApplication .NetworkManagement .MasterToSlave 4#u8 else .HashProcedure 2#u8)
  | 0x93 => some (if gen5 then .OmsApplication .TransportOnly .MasterToSlave 4#u8 else .HashProcedure 3#u8)
  | 0x9E => some (.OmsApplication .TlsHandshake .SlaveToMaster 4#u8)
  | 0x9F => some (.OmsApplication .TlsHandshake .SlaveToMaster 12#u8)
  | 0xB1 => some .OutputRAMContent
  | 0xB2 => some .WriteRAMContent
  | 0xB3 => some .StartCalibrationTestMode
  | 0xB4 => some .ReadEEPROM
  | 0xB6 => some .StartSoftwareTest
  | 0xB8 => some .SetBaudRate300
  | 0xB9 => some .SetBaudRate600
  | 0xBA => some .SetBaudRate1200
  | 0xBB => some .SetBaudRate2400
  | 0xBC => some .SetBaudRate4800
  | 0xBD => some .SetBaudRate9600
  | 0xBE => some .SetBaudRate19200
  | 0xBF => some .SetBaudRate38400
  | 0xC0 => some (.OmsApplication .ImageTransfer .MasterToSlave 12#u8)
  | 0xC1 => some (.OmsApplication .ImageTransfer .SlaveToMaster 4#u8)
  | 0xC2 => some (.OmsApplication .ImageTransfer .SlaveToMaster 12#u8)
  | 0xC3 => some .SecurityTransferCommandLong
  | 0xC4 => some .SecurityTransferResponseShort
  | 0xC5 => some (.OmsApplication .SecurityTransfer .SlaveToMaster 12#u8)
  | 0xC6 => some (.OmsApplication .SecurityTransfer .MasterToSlave 4#u8)
  | 0xC7 => some (.OmsApplication .ImageTransfer .MasterToSlave 4#u8)
  | _ =>
    if 0x90 ≤ code ∧ code ≤ 0x97 then some (.HashProcedure ⟨BitVec.ofNat 8 (code - 0x90)⟩)
    else if 0xA0 ≤ code ∧ code ≤ 0xAF then some .ApplicationLayerShortTransport
    else none

def outcome (byte : U8) (choice : Option ControlInformation) :
    core.result.Result ControlInformation ApplicationLayerError :=
  choice.elim (.Err (.InvalidControlInformation byte)) .Ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem control_from (byte : U8) :
    ControlInformation.from byte = ok (outcome byte (selected generationFive byte.val)) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> first
    | rfl
    | change (ok _ >>= _) = _; rw [bind_tc_ok]; rfl

def bodyChoice (code length : Nat) : Option ControlInformation :=
  if length < 5 ∧ (code = 0x92 ∨ code = 0x93) then selected false code
  else selected generationFive code

theorem control_at_body (body : Slice U8) (byte : U8) :
    ProductionApplicationEntry.controlOutcome body byte = ok (outcome byte (bodyChoice byte.val body.val.length)) := by
  by_cases short : body.len < 5#usize
  · have small : body.val.length < 5 := by simpa [UScalar.lt_equiv, Slice.length] using short
    by_cases two : byte = 0x92#u8
    · subst byte
      change (if body.len < 5#usize then _ else _) = _
      simp [short, bodyChoice, small, selected, outcome]
    by_cases three : byte = 0x93#u8
    · subst byte
      change (if body.len < 5#usize then _ else _) = _
      simp [short, bodyChoice, small, selected, outcome]
    have neq2 : byte.val ≠ 0x92 := by intro eq; apply two; exact UScalar.eq_of_val_eq eq
    have neq3 : byte.val ≠ 0x93 := by intro eq; apply three; exact UScalar.eq_of_val_eq eq
    simp [bodyChoice, neq2, neq3]
    unfold ProductionApplicationEntry.controlOutcome
    split <;> first | contradiction | exact control_from _
  · have large : ¬body.val.length < 5 := by simpa [UScalar.lt_equiv, Slice.length] using short
    simp [bodyChoice, large]
    unfold ProductionApplicationEntry.controlOutcome
    split <;> simp [short, control_from]

#print axioms control_at_body
#print axioms control_from

end ProductionWireControl
