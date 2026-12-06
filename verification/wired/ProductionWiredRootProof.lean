import WiredRootRecordSelection

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer

namespace ProductionWiredRoot

abbrev Packet := MbusData WiredFrame
abbrev Application := core.result.Result m_bus_application_layer.UserDataBlock m_bus_core.ApplicationLayerError

noncomputable abbrev legacy :=
  MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from

noncomputable abbrev strict := MbusDataAWiredFrame.parse_strict_wired_afl

noncomputable abbrev link :=
  WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from

def payload (frame : WiredFrame) : Option (Slice U8) :=
  match frame with
  | .LongFrame _ _ data | .ControlFrame _ _ data => some data
  | .SingleCharacter _ | .ShortFrame _ _ => none

noncomputable def assemble (frame : WiredFrame) (application : Slice U8 → Result Application) :
    Result Packet := do
  match payload frame with
  | none => ok ⟨frame, none, none, none⟩
  | some data =>
    let result ← application data
    match result with
    | .Err error => ok ⟨frame, none, none, some error⟩
    | .Ok block =>
      ok ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩

noncomputable def parserFor (strictAfl : Bool) : Slice U8 → Result Application :=
  if strictAfl then m_bus_application_layer.parse_application_layer_strict_afl
  else m_bus_application_layer.parse_application_layer

theorem assembly_exact (frame : WiredFrame) (strictAfl : Bool) :
    MbusDataAWiredFrame.from_wired_frame_with frame strictAfl =
      assemble frame (parserFor strictAfl) := by
  cases strictAfl <;> cases frame <;> simp [MbusDataAWiredFrame.from_wired_frame_with,
    MbusDataAWiredFrame.from_wired_payload, assemble, payload, parserFor]
  all_goals
    congr
    funext result
    cases result <;> simp [RootRecordSelection.records_exact]

def require (packet : Packet) : core.result.Result Packet MbusError :=
  match packet.application_error with
  | some error => .Err (.ApplicationLayerError error)
  | none => .Ok packet

private theorem require_exact (packet : Packet) :
    packet.require_application = ok (require packet) := by
  cases error : packet.application_error <;> simp [MbusData.require_application, require, error]

noncomputable def outcome (data : Slice U8) (strictAfl : Bool) :
    Result (core.result.Result Packet MbusError) := do
  let decoded ← link data
  match decoded with
  | .Err error => ok (.Err (.FrameError error))
  | .Ok frame =>
    let packet ← assemble frame (parserFor strictAfl)
    ok (if strictAfl then require packet else .Ok packet)

theorem legacy_exact (data : Slice U8) : legacy data = outcome data false := by
  unfold legacy MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from outcome link
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from, assembly_exact]

theorem strict_exact (data : Slice U8) : strict data = outcome data true := by
  unfold strict MbusDataAWiredFrame.parse_strict_wired_afl outcome link
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from, assembly_exact, require_exact]

theorem legacy_preserves_failed_application (data : Slice U8) (frame : WiredFrame) (body : Slice U8)
    (error : m_bus_core.ApplicationLayerError)
    (linked : link data = ok (.Ok frame)) (hasPayload : payload frame = some body)
    (failed : m_bus_application_layer.parse_application_layer body = ok (.Err error)) :
    legacy data = ok (.Ok ⟨frame, none, none, some error⟩) := by
  simp [legacy_exact, outcome, linked, assemble, hasPayload, parserFor, failed]

theorem strict_rejects_failed_application (data : Slice U8) (frame : WiredFrame) (body : Slice U8)
    (error : m_bus_core.ApplicationLayerError)
    (linked : link data = ok (.Ok frame)) (hasPayload : payload frame = some body)
    (failed : m_bus_application_layer.parse_application_layer_strict_afl body = ok (.Err error)) :
    strict data = ok (.Err (.ApplicationLayerError error)) := by
  simp [strict_exact, outcome, linked, assemble, hasPayload, parserFor, failed, require]

#print axioms assembly_exact
#print axioms legacy_exact
#print axioms strict_exact

end ProductionWiredRoot
