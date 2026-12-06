import ProductionWirelessStripProof

open Aeneas Aeneas.Std Result WP m_bus_parser

namespace ProductionWirelessNormalization

noncomputable def attempt (detectCrc : Bool) (data : Slice U8) :=
  if detectCrc then
    wireless_mbus_link_layer.WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data
  else wireless_mbus_link_layer.WirelessFrame.from_crc_free data

def outcome (selected written : Slice U8)
    (decoded : core.result.Result wireless_mbus_link_layer.WirelessFrame wireless_mbus_link_layer.FrameError) :
    core.result.Result (Slice U8 × wireless_mbus_link_layer.WirelessFrame) MbusError × Slice U8 :=
  (match decoded with
  | .Ok frame => .Ok (selected, frame)
  | .Err error => .Err (.WirelessFrameError error), written)

theorem route (data buffer : Slice U8) :
    mbus_data.normalized_wireless_frame data buffer = (do
      let (stripped, written) ← wireless_mbus_link_layer.strip_format_a_crcs data buffer
      match stripped with
      | none =>
        let decoded ← attempt true data
        ok (outcome data written decoded)
      | some selected =>
        let decoded ← attempt false selected
        ok (outcome selected written decoded)) := by
  unfold mbus_data.normalized_wireless_frame
  apply congrArg (fun next => Std.bind (wireless_mbus_link_layer.strip_format_a_crcs data buffer) next)
  funext pair
  obtain ⟨stripped, written⟩ := pair
  cases stripped with
  | none =>
    apply congrArg (fun next => Std.bind (attempt true data) next)
    funext decoded
    cases decoded <;> simp [outcome, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      MbusError.Insts.CoreConvertFromFrameError.from]
  | some selected =>
    apply congrArg (fun next => Std.bind (attempt false selected) next)
    funext decoded
    cases decoded <;> simp [outcome, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      MbusError.Insts.CoreConvertFromFrameError.from]

theorem fallback (data buffer : Slice U8)
    (stripping : wireless_mbus_link_layer.strip_format_a_crcs data buffer = ok (none, buffer)) :
    mbus_data.normalized_wireless_frame data buffer = (do
      let decoded ← attempt true data
      ok (outcome data buffer decoded)) := by
  rw [route, stripping]
  simp

theorem short_buffer (data buffer : Slice U8) (short : buffer.val.length < data.val.length) :
    mbus_data.normalized_wireless_frame data buffer = (do
      let decoded ← attempt true data
      ok (outcome data buffer decoded)) :=
  fallback data buffer (ProductionWirelessStrip.rejected_for_capacity data buffer short)

theorem invalid_header (data buffer : Slice U8)
    (invalid : wireless_mbus_link_layer.validate_format_a_header data = ok none)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ()) :
    mbus_data.normalized_wireless_frame data buffer = (do
      let decoded ← attempt true data
      ok (outcome data buffer decoded)) := by
  apply fallback
  apply ProductionWirelessStrip.rejected_for_header data buffer invalid
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    TrustedRustStdModel.option_never_discriminant_zero, assumeTrue]

theorem stripped (data buffer : Slice U8)
    (payload : List U8 → List U8) (next : ProductionWirelessStrip.ChunkLaw payload)
    (empty : payload [] = []) (bounded : ∀ bytes, (payload bytes).length ≤ bytes.length)
    (capacity : data.val.length ≤ buffer.val.length) (long : 12 ≤ data.val.length)
    (valid : wireless_mbus_link_layer.validate_format_a_header data = ok (some ())) :
    ∃ normalized written,
      normalized.val = ProductionWirelessStrip.normalizedFrame payload data.val ∧
      written.val = normalized.val ++ buffer.val.drop normalized.val.length ∧
      mbus_data.normalized_wireless_frame data buffer = (do
        let decoded ← attempt false normalized
        ok (outcome normalized written decoded)) := by
  have checked := ProductionWirelessStrip.strip_format_a_success data buffer payload
    next empty bounded capacity valid long
  generalize h : wireless_mbus_link_layer.strip_format_a_crcs data buffer = result at checked
  cases result with
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | div => exact False.elim (spec_div.mp checked)
  | ret pair =>
    obtain ⟨stripped, written⟩ := pair
    obtain ⟨⟨normalized, rfl, bytes⟩, suffix⟩ := (spec_ok _).mp checked
    refine ⟨normalized, written, bytes, ?_, ?_⟩
    · simpa only [bytes] using suffix
    · rw [route]
      rw [h]
      simp

#print axioms short_buffer
#print axioms stripped

end ProductionWirelessNormalization
