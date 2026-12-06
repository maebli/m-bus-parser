import NormalizedFormatAValidatorCoreProof
import ProductionWirelessHeaderIntegrityProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessValidator

theorem split_last_chunk : ActualFormatAValidator.SplitLastChunkLaw := by
  intro bytes
  unfold core.slice.Slice.split_last_chunk TrustedRustStdModel.sliceSplitLastChunk
  split
  · simp only [spec_ok, Option.elim, Slice.from_val, Array.make_val]
    exact ⟨by assumption, rfl, rfl⟩
  · simp only [spec_ok, Option.elim]
    scalar_tac

theorem exact_acceptance (data : Slice U8) :
    validate_format_a_header data =
      ok (FormatAValidationMath.validateCompatible WirelessCrc.checksum data.val) := by
  have empty : ActualFormatAValidator.residual Unit none = ok none := by
    simp [ActualFormatAValidator.residual,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      TrustedRustStdModel.option_never_discriminant_zero, core.intrinsics.assume, TrustedRustStdModel.assume]
  have checked := ActualFormatAValidator.compatible_correct split_last_chunk empty data
  generalize result : validate_format_a_header data = returned at checked ⊢
  cases returned with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret value => exact congrArg ok ((spec_ok value).mp checked)

theorem bad_header_crc (data : Slice U8)
    (long : 12 ≤ data.val.length)
    (bad : ¬FormatAValidationMath.matchesCrc WirelessCrc.checksum
      (data.val.take 10) ((data.val.drop 10).take 2)) :
    validate_format_a_header data = ok none := by
  rw [exact_acceptance data]
  unfold FormatAValidationMath.validateCompatible
  rw [ite_eq_left long, ite_eq_right bad]

theorem compatible_wrong_geometry (data : Slice U8)
    (long : 12 ≤ data.val.length)
    (valid : FormatAValidationMath.matchesCrc WirelessCrc.checksum
      (data.val.take 10) ((data.val.drop 10).take 2))
    (geometry : let declared := data.val[0]!.val + 1
      ¬(10 ≤ declared ∧ data.val.length = FormatAValidationMath.wireSize declared)) :
    validate_format_a_header data = ok (some ()) := by
  rw [exact_acceptance data]
  unfold FormatAValidationMath.validateCompatible
  rw [ite_eq_left long, ite_eq_left valid]
  exact congrArg ok (ite_eq_right geometry)

noncomputable def strips (data buffer : Slice U8) : Prop :=
  data.val.length ≤ buffer.val.length ∧
    FormatAValidationMath.validateCompatible WirelessCrc.checksum data.val = some ()

open scoped Classical in
theorem strip_exact (data buffer : Slice U8) :
    strip_format_a_crcs data buffer ⦃ (result : Option (Slice U8)) (written : Slice U8) =>
      if strips data buffer then
        ∃ normalized, result = some normalized ∧
          normalized.val =
            ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
          written.val = normalized.val ++ buffer.val.drop normalized.val.length
      else result = none ∧ written = buffer ⦄ := by
  classical
  by_cases fits : data.val.length ≤ buffer.val.length
  · cases outcome : FormatAValidationMath.validateCompatible WirelessCrc.checksum data.val with
    | none =>
      have invalid : validate_format_a_header data = ok none := (exact_acceptance data).trans (congrArg ok outcome)
      have empty : core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          (Slice U8) none = ok none := by
        simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          TrustedRustStdModel.option_never_discriminant_zero, core.intrinsics.assume, TrustedRustStdModel.assume]
      rw [ProductionWirelessStrip.rejected_for_header data buffer invalid empty]
      simp [spec_ok, strips, outcome]
    | some accepted =>
      cases accepted
      have valid : validate_format_a_header data = ok (some ()) :=
        (exact_acceptance data).trans (congrArg ok outcome)
      have long := (ProductionWirelessHeaderIntegrity.successful_header data rfl valid).1
      apply spec_mono
        (ProductionWirelessStrip.strip_format_a_success data buffer ProductionWirelessChunk.payload
          ProductionWirelessChunk.chunk_law ProductionWirelessChunk.payload_empty
          ProductionWirelessChunk.payload_bounded fits valid long)
      rintro ⟨result, written⟩ ⟨⟨normalized, rfl, expected⟩, suffix⟩
      have success : strips data buffer := ⟨fits, outcome⟩
      simp only [WP.uncurry', success, ↓reduceIte]
      exact ⟨normalized, rfl, expected, by simpa only [expected] using suffix⟩
  · rw [ProductionWirelessStrip.rejected_for_capacity data buffer (by omega)]
    simp [spec_ok, strips, fits]

open scoped Classical in
theorem normalization_exact (data buffer : Slice U8) :
    if strips data buffer then
      ∃ normalized written,
        normalized.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = normalized.val ++ buffer.val.drop normalized.val.length ∧
        mbus_data.normalized_wireless_frame data buffer = (do
          let decoded ← ProductionWirelessNormalization.attempt false normalized
          ok (ProductionWirelessNormalization.outcome normalized written decoded))
    else
      mbus_data.normalized_wireless_frame data buffer = (do
        let decoded ← ProductionWirelessNormalization.attempt true data
        ok (ProductionWirelessNormalization.outcome data buffer decoded)) := by
  have checked := strip_exact data buffer
  generalize h : strip_format_a_crcs data buffer = returned at checked
  cases returned with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret pair =>
    obtain ⟨result, written⟩ := pair
    have returned := (spec_ok _).mp checked
    by_cases strip : strips data buffer
    · simp only [strip, ↓reduceIte, WP.uncurry'] at returned ⊢
      obtain ⟨normalized, rfl, expected, suffix⟩ := returned
      refine ⟨normalized, written, expected, suffix, ?_⟩
      rw [ProductionWirelessNormalization.route, h, bind_ok]
      rfl
    · simp only [strip, ↓reduceIte, WP.uncurry'] at returned ⊢
      obtain ⟨empty, same⟩ := returned
      exact ProductionWirelessNormalization.fallback data buffer (by simpa only [empty, same] using h)

#print axioms split_last_chunk
#print axioms exact_acceptance
#print axioms strip_exact
#print axioms normalization_exact

end ProductionWirelessValidator
