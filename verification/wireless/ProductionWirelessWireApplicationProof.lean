import ProductionWirelessApplicationComposition
import ProductionWirelessNormalizedRootProof
import ProductionWirelessStrictValidatorProof
import WirelessRootEllIiPublic

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch

namespace ProductionWirelessWireApplication

private theorem result_option : ProductionWireless.OptionLaw := by
  intro value
  cases value <;> rfl

private theorem then_some : ProductionWireless.ThenSomeLaw := by
  intro keep value
  cases keep <;> rfl

private theorem frame_assembly (frame : WirelessFrame) (strict : Bool) :
    MbusDataAWirelessFrame.from_wireless_frame_with frame strict =
      ProductionRootApplication.assembly frame strict :=
  ProductionRootApplication.assembly_exact frame strict
    (ProductionPublicDispatch.first_byte frame.data)
    (ProductionPublicDispatch.authentication_marker frame.data)

private theorem link_returns (data : Slice U8) (detect : Bool) :
    ∃ decoded, ProductionWireless.frameOutcome data detect decoded ∧
      ProductionWirelessNormalization.attempt detect data = ok decoded := by
  have checked := ProductionWirelessRoot.linked data detect rfl result_option (fun _ => ⟨then_some, rfl⟩)
  change ProductionWirelessNormalization.attempt detect data ⦃ _ ⦄ at checked
  generalize run : ProductionWirelessNormalization.attempt detect data = result at checked ⊢
  cases result with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret decoded => exact ⟨decoded, (spec_ok _).mp checked, rfl⟩

noncomputable def normalizedApplication (data buffer : Slice U8) (strict : Bool) :
    Result (core.result.Result Packet MbusError) :=
  Std.bind (normalized_wireless_frame data buffer)
    (if strict then ProductionWirelessNormalizedRoot.assembleStrict
     else ProductionWirelessNormalizedRoot.assemble)

private theorem apply_application (wire written : Slice U8) (strict : Bool)
    (decoded : core.result.Result WirelessFrame FrameError) :
    (if strict then ProductionWirelessNormalizedRoot.assembleStrict
     else ProductionWirelessNormalizedRoot.assemble)
        (ProductionWirelessNormalization.outcome wire written decoded) =
      outcomeWith ProductionRootApplication.assembly (ok decoded) strict := by
  cases decoded with
  | Err _ => cases strict <;> simp [ProductionWirelessNormalization.outcome,
      ProductionWirelessNormalizedRoot.assemble, ProductionWirelessNormalizedRoot.assembleStrict, outcomeWith]
  | Ok frame =>
    cases strict
    · change (do
        let packet ← MbusDataAWirelessFrame.from_wireless_frame frame
        ok (core.result.Result.Ok packet)) = _
      unfold MbusDataAWirelessFrame.from_wireless_frame
      rw [frame_assembly]
      simp only [outcomeWith, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      rfl
    · change (do
        let packet ← MbusDataAWirelessFrame.from_wireless_frame_with frame true
        packet.require_application) = _
      rw [frame_assembly]
      unfold outcomeWith
      simp only [Std.bind_ok, ↓reduceIte]
      apply congrArg (fun next => Std.bind (ProductionRootApplication.assembly frame true) next)
      funext packet
      exact ProductionRootAssembly.require_application WirelessFrame packet

theorem public_raw (data : Slice U8) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      legacy data = outcomeWith ProductionRootApplication.assembly (ok decoded) false ∧
      ProductionWirelessDispatch.strict data =
        outcomeWith ProductionRootApplication.assembly (ok decoded) true := by
  obtain ⟨decoded, agrees, returned⟩ := link_returns data true
  change link data = ok decoded at returned
  refine ⟨decoded, agrees, ?_, ?_⟩
  · rw [ProductionRootApplication.legacy_exact data ProductionPublicDispatch.first_byte
      ProductionPublicDispatch.authentication_marker, returned]
  · rw [ProductionRootApplication.strict_exact data ProductionPublicDispatch.first_byte
      ProductionPublicDispatch.authentication_marker, returned]

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ProductionWirelessNormalization.attempt
        (if ProductionWirelessValidator.strips data buffer then false else true) wire = ok decoded ∧
      ∀ strict, normalizedApplication data buffer strict =
        outcomeWith ProductionRootApplication.assembly (ok decoded) strict := by
  have normalized := ProductionWirelessValidator.normalization_exact data buffer
  by_cases strip : ProductionWirelessValidator.strips data buffer
  · simp only [strip, ↓reduceIte] at normalized ⊢
    obtain ⟨wire, written, bytes, suffix, exactRoute⟩ := normalized
    obtain ⟨decoded, agrees, link⟩ := link_returns wire false
    refine ⟨wire, written, decoded, ⟨bytes, suffix⟩, agrees, link, ?_⟩
    intro strict
    rw [normalizedApplication, exactRoute, link, Std.bind_ok, Std.bind_ok, apply_application]
  · simp only [strip, ↓reduceIte] at normalized ⊢
    obtain ⟨decoded, agrees, link⟩ := link_returns data true
    refine ⟨data, buffer, decoded, ⟨rfl, rfl⟩, agrees, link, ?_⟩
    intro strict
    rw [normalizedApplication, normalized, link, Std.bind_ok, Std.bind_ok, apply_application]

theorem fallback_public (data buffer : Slice U8)
    (fallback : ¬ProductionWirelessValidator.strips data buffer) :
    normalizedApplication data buffer false = legacy data ∧
      normalizedApplication data buffer true = ProductionWirelessDispatch.strict data := by
  have checked := ProductionWirelessValidator.strip_exact data buffer
  generalize stripping : strip_format_a_crcs data buffer = actual at checked
  cases actual with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret pair =>
    obtain ⟨result, written⟩ := pair
    have rejected := (spec_ok _).mp checked
    simp only [WP.uncurry', fallback, ↓reduceIte] at rejected
    obtain ⟨empty, same⟩ := rejected
    have exactStrip : strip_format_a_crcs data buffer = ok (none, buffer) := by
      simpa only [empty, same] using stripping
    constructor
    · change Std.bind (normalized_wireless_frame data buffer) ProductionWirelessNormalizedRoot.assemble = _
      rw [ProductionWirelessNormalizedRoot.assembled_choice, exactStrip, Std.bind_ok]
      rfl
    · exact ProductionWirelessNormalizedRoot.strict_fallback data buffer exactStrip

theorem accepted_format_a_from_wire (data buffer : Slice U8) (frame : FormatAFrame)
    (strictFormatA : FormatAFrame.new_strict data = ok (some frame))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      crcFree wire = outcomeWith ProductionRootApplication.assembly (ok decoded) false ∧
      ∀ strict, normalizedApplication data buffer strict =
        outcomeWith ProductionRootApplication.assembly (ok decoded) strict := by
  have strips : ProductionWirelessValidator.strips data buffer :=
    ⟨capacity, (ProductionWirelessValidator.strict_accepts_integrity data frame strictFormatA).2.2⟩
  obtain ⟨wire, written, decoded, bytes, agrees, parsed, exact⟩ := normalized_from_wire data buffer
  simp only [strips, ↓reduceIte] at bytes agrees parsed
  refine ⟨wire, written, decoded, bytes.1, bytes.2, agrees, ?_, exact⟩
  change WirelessFrame.from_crc_free wire = ok decoded at parsed
  rw [ProductionRootApplication.crc_free_exact wire ProductionPublicDispatch.first_byte
    ProductionPublicDispatch.authentication_marker, parsed]

#print axioms public_raw
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessWireApplication
