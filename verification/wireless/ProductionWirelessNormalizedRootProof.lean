import ProductionWirelessNormalizationProof
import ProductionWirelessRootProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data m_bus_parser.wireless_mbus_link_layer
open ProductionRootAssembly

namespace ProductionWirelessNormalizedRoot

noncomputable def assemble
    (result : core.result.Result (Slice U8 × WirelessFrame) MbusError × Slice U8) :
    Result (core.result.Result (MbusData WirelessFrame) MbusError) :=
  match result.1 with
  | .Ok (_, frame) => do
    let packet ← MbusDataAWirelessFrame.from_wireless_frame frame
    ok (.Ok packet)
  | .Err error => ok (.Err error)

theorem assembled_choice (data buffer : Slice U8) :
    Std.bind (normalized_wireless_frame data buffer) assemble = (do
      let (normalized, _) ← strip_format_a_crcs data buffer
      match normalized with
      | none => ProductionWirelessRoot.parse true data
      | some bytes => ProductionWirelessRoot.parse false bytes) := by
  rw [ProductionWirelessNormalization.route, Std.bind_assoc]
  apply congrArg (fun next => Std.bind (strip_format_a_crcs data buffer) next)
  funext pair
  obtain ⟨normalized, written⟩ := pair
  cases normalized with
  | none =>
    change Std.bind (do
      let decoded ← ProductionWirelessNormalization.attempt true data
      ok (ProductionWirelessNormalization.outcome data written decoded)) assemble =
        ProductionWirelessRoot.parse true data
    rw [ProductionWirelessRoot.forwards_exactly, Std.bind_assoc]
    unfold wirelessOutcome
    apply congrArg (fun next => Std.bind (ProductionWirelessNormalization.attempt true data) next)
    funext decoded
    cases decoded <;> simp [ProductionWirelessNormalization.outcome, assemble]
  | some bytes =>
    change Std.bind (do
      let decoded ← ProductionWirelessNormalization.attempt false bytes
      ok (ProductionWirelessNormalization.outcome bytes written decoded)) assemble =
        ProductionWirelessRoot.parse false bytes
    rw [ProductionWirelessRoot.forwards_exactly, Std.bind_assoc]
    unfold wirelessOutcome
    apply congrArg (fun next => Std.bind (ProductionWirelessNormalization.attempt false bytes) next)
    funext decoded
    cases decoded <;> simp [ProductionWirelessNormalization.outcome, assemble]

noncomputable def assembleStrict
    (result : core.result.Result (Slice U8 × WirelessFrame) MbusError × Slice U8) :
    Result (core.result.Result (MbusData WirelessFrame) MbusError) :=
  match result.1 with
  | .Ok (_, frame) => do
    let packet ← MbusDataAWirelessFrame.from_wireless_frame_with frame true
    packet.require_application
  | .Err error => ok (.Err error)

theorem strict_fallback (data buffer : Slice U8)
    (stripping : strip_format_a_crcs data buffer = ok (none, buffer)) :
    Std.bind (normalized_wireless_frame data buffer) assembleStrict =
      MbusDataAWirelessFrame.parse_strict_wireless_afl data := by
  rw [ProductionWirelessNormalization.fallback data buffer stripping, Std.bind_assoc]
  unfold MbusDataAWirelessFrame.parse_strict_wireless_afl
  apply congrArg (fun next => Std.bind (ProductionWirelessNormalization.attempt true data) next)
  funext decoded
  cases decoded <;> simp [ProductionWirelessNormalization.outcome, assembleStrict,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from]

#print axioms assembled_choice
#print axioms strict_fallback

end ProductionWirelessNormalizedRoot
