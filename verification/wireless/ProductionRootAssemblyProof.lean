import ProductionRootAssembly

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer

namespace ProductionRootAssembly

noncomputable abbrev legacy :=
  MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from

noncomputable abbrev crcFree := MbusDataAWirelessFrame.from_crc_free

noncomputable abbrev linkLegacy :=
  WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from

noncomputable def wirelessOutcome (link : Result (core.result.Result WirelessFrame FrameError))
    (assemble : WirelessFrame → Result (MbusData WirelessFrame)) :
    Result (core.result.Result (MbusData WirelessFrame) MbusError) := do
  let result ← link
  match result with
  | .Ok frame =>
    let assembled ← assemble frame
    ok (.Ok assembled)
  | .Err error => ok (.Err (.WirelessFrameError error))

theorem wireless_legacy (data : Slice U8) :
    legacy data =
      wirelessOutcome (linkLegacy data) MbusDataAWirelessFrame.from_wireless_frame := by
  unfold legacy MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
    wirelessOutcome
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from]

theorem wireless_crc_free (data : Slice U8) :
    crcFree data =
      wirelessOutcome (WirelessFrame.from_crc_free data) MbusDataAWirelessFrame.from_wireless_frame := by
  unfold crcFree MbusDataAWirelessFrame.from_crc_free wirelessOutcome
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from]

theorem require_application (F : Type) (frame : MbusData F) :
    frame.require_application = ok
      (match frame.application_error with
      | none => .Ok frame
      | some error => .Err (.ApplicationLayerError error)) := by
  unfold MbusData.require_application
  cases frame.application_error <;> simp

#print axioms wireless_legacy
#print axioms wireless_crc_free
#print axioms require_application

end ProductionRootAssembly
