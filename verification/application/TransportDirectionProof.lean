import ControlCodeProof
import OmsDirection

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace TransportDirection

def expected (byte : U8) : core.result.Result Direction m_bus_application_layer.m_bus_core.ApplicationLayerError :=
  let n := byte.val
  if (0x6E ≤ n ∧ n ≤ 0x7F) ∨ (0x8A ≤ n ∧ n ≤ 0x8E) ∨ (0xA0 ≤ n ∧ n ≤ 0xAF) then
    .Ok .SlaveToMaster
  else if n ∈ [0x50, 0x51, 0x52, 0x54, 0x5A, 0x5B, 0x5C, 0x60, 0x61, 0x64, 0x65, 0x89,
               0xB1, 0xB2, 0xB3, 0xB4, 0xB6] ∨
      (0x69 ≤ n ∧ n ≤ 0x6D) ∨ (0x80 ≤ n ∧ n ≤ 0x85) ∨ (0x90 ≤ n ∧ n ≤ 0x97) ∨ (0xB8 ≤ n ∧ n ≤ 0xBF) then
    .Ok .MasterToSlave
  else .Err (.InvalidControlInformation byte)

private def orientation : ControlInformation → Direction
  | .SendErrorStatus | .SendAlarmStatus | .ResponseWithVariableDataStructure _ | .ResponseWithFixedDataStructure
  | .ApplicationErrorShortTransport | .ApplicationErrorLongTransport | .AlarmShortTransport | .AlarmLongTransport
  | .ApplicationLayerNoTransport | .ApplicationLayerCompactFrameNoTransport | .ApplicationLayerShortTransport
  | .ApplicationLayerCompactFrameShortTransport | .CosemApplicationLayerLongTransport | .CosemApplicationLayerShortTransport
  | .ObisApplicationLayerReservedLongTransport | .ObisApplicationLayerReservedShortTransport
  | .TransportLayerShortMeterToReadout | .TransportLayerLongMeterToReadout
  | .ExtendedLinkLayerI | .ExtendedLinkLayerII | .ExtendedLinkLayerIII => .SlaveToMaster
  | _ => .MasterToSlave

private def project : core.result.Result ControlInformation m_bus_application_layer.m_bus_core.ApplicationLayerError →
    core.result.Result Direction m_bus_application_layer.m_bus_core.ApplicationLayerError
  | .Ok info => .Ok (orientation info)
  | .Err error => .Err error

private theorem orientation_correct (ci : ControlInformation) :
    Direction.Insts.CoreConvertFromControlInformation.from ci = ok (orientation ci) := by cases ci <;> rfl

private theorem project_expected (byte : U8) : project (decode byte) = expected byte := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> rfl

theorem direction_correct (header : ShortTplHeader) :
    header.direction ⦃ result => result = expected header.control_information ⦄ := by
  unfold ShortTplHeader.direction
  rw [decode_correct, ← project_expected]
  cases decode header.control_information <;>
    simp [project, core.result.Result.Insts.CoreOpsTry.branch, orientation_correct,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

def omsTable1Direction : Nat → Option Direction :=
  OmsDirection.table1 .MasterToSlave .SlaveToMaster

def unsupportedDirectionalCodes : List Nat :=
  [0x53, 0x55, 0x56, 0x57, 0x5F, 0x62, 0x66, 0x67, 0x68, 0x87, 0x88, 0x9E, 0x9F,
   0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7]

private def agreesWithTable1 (ci : U8)
    (result : core.result.Result Direction m_bus_application_layer.m_bus_core.ApplicationLayerError) : Prop :=
  match omsTable1Direction ci.val with
  | none => True
  | some direction => result = if ci.val ∈ unsupportedDirectionalCodes then .Err (.InvalidControlInformation ci)
      else .Ok direction

theorem table1_direction (header : ShortTplHeader) :
    header.direction ⦃ result => agreesWithTable1 header.control_information result ⦄ := by
  apply spec_mono (direction_correct header)
  rintro _ rfl
  obtain ⟨⟨⟨byte⟩⟩, access, status, config⟩ := header
  change Fin 256 at byte
  fin_cases byte <;> first | exact True.intro | rfl

#print axioms decode_correct
#print axioms table1_direction
#print axioms direction_correct

end TransportDirection
