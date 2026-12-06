import ControlInformation
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace TransportDirection

def decode (byte : U8) : core.result.Result ControlInformation m_bus_application_layer.m_bus_core.ApplicationLayerError :=
  match byte.val with
  | 0x50 => .Ok .ResetAtApplicationLevel
  | 0x51 => .Ok .SendData
  | 0x52 => .Ok .SelectSlave
  | 0x54 => .Ok .RequestSelectedApplication
  | 0x5A => .Ok .DataSentWithShortTransportLayer
  | 0x5B => .Ok .DataSentWithLongTransportLayer
  | 0x5C => .Ok .SynchronizeSlave
  | 0x60 => .Ok .CosemDataWithLongTransportLayer
  | 0x61 => .Ok .CosemDataWithShortTransportLayer
  | 0x64 => .Ok .ObisDataReservedLongTransportLayer
  | 0x65 => .Ok .ObisDataReservedShortTransportLayer
  | 0x69 => .Ok .ApplicationLayerFormatFrameNoTransport
  | 0x6A => .Ok .ApplicationLayerFormatFrameShortTransport
  | 0x6B => .Ok .ApplicationLayerFormatFrameLongTransport
  | 0x6C => .Ok .ClockSyncAbsolute
  | 0x6D => .Ok .ClockSyncRelative
  | 0x6E => .Ok .ApplicationErrorShortTransport
  | 0x6F => .Ok .ApplicationErrorLongTransport
  | 0x70 => .Ok .SendErrorStatus
  | 0x71 => .Ok .SendAlarmStatus
  | 0x72 => .Ok (.ResponseWithVariableDataStructure false)
  | 0x73 => .Ok .ResponseWithFixedDataStructure
  | 0x74 => .Ok .AlarmShortTransport
  | 0x75 => .Ok .AlarmLongTransport
  | 0x76 => .Ok (.ResponseWithVariableDataStructure true)
  | 0x77 => .Ok .ResponseWithFixedDataStructure
  | 0x78 => .Ok .ApplicationLayerNoTransport
  | 0x79 => .Ok .ApplicationLayerCompactFrameNoTransport
  | 0x7A => .Ok .ApplicationLayerShortTransport
  | 0x7B => .Ok .ApplicationLayerCompactFrameShortTransport
  | 0x7C => .Ok .CosemApplicationLayerLongTransport
  | 0x7D => .Ok .CosemApplicationLayerShortTransport
  | 0x7E => .Ok .ObisApplicationLayerReservedLongTransport
  | 0x7F => .Ok .ObisApplicationLayerReservedShortTransport
  | 0x80 => .Ok .TransportLayerLongReadoutToMeter
  | 0x81 => .Ok .NetworkLayerData
  | 0x82 => .Ok .FutureUse
  | 0x83 => .Ok .NetworkManagementApplication
  | 0x84 => .Ok .TransportLayerCompactFrame
  | 0x85 => .Ok .TransportLayerFormatFrame
  | 0x89 => .Ok .NetworkManagementDataReserved
  | 0x8A => .Ok .TransportLayerShortMeterToReadout
  | 0x8B => .Ok .TransportLayerLongMeterToReadout
  | 0x8C => .Ok .ExtendedLinkLayerI
  | 0x8D => .Ok .ExtendedLinkLayerII
  | 0x8E => .Ok .ExtendedLinkLayerIII
  | 0xB1 => .Ok .OutputRAMContent
  | 0xB2 => .Ok .WriteRAMContent
  | 0xB3 => .Ok .StartCalibrationTestMode
  | 0xB4 => .Ok .ReadEEPROM
  | 0xB6 => .Ok .StartSoftwareTest
  | 0xB8 => .Ok .SetBaudRate300
  | 0xB9 => .Ok .SetBaudRate600
  | 0xBA => .Ok .SetBaudRate1200
  | 0xBB => .Ok .SetBaudRate2400
  | 0xBC => .Ok .SetBaudRate4800
  | 0xBD => .Ok .SetBaudRate9600
  | 0xBE => .Ok .SetBaudRate19200
  | 0xBF => .Ok .SetBaudRate38400
  | n =>
      if h : 0x90 ≤ n ∧ n ≤ 0x97 then
        .Ok (.HashProcedure (U8.ofNatCore (n - 0x90) (by change n - 144 < 256; omega)))
      else if 0xA0 ≤ n ∧ n ≤ 0xAF then .Ok .ApplicationLayerShortTransport
      else .Err (.InvalidControlInformation byte)

set_option maxHeartbeats 2000000 in
theorem decode_correct (byte : U8) : ControlInformation.from byte = ok (decode byte) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> try rfl
  all_goals first
    | change (do let i ← ok (_ : U8); ok (core.result.Result.Ok (ControlInformation.ResponseWithVariableDataStructure (i != 0#u8)))) = _
      simp only [bind_tc_ok]
      rfl
    | change (do let i ← ok (_ : U8); ok (core.result.Result.Ok (ControlInformation.HashProcedure i))) = _
      simp only [bind_tc_ok]
      rfl

end TransportDirection
