import NormalizedStrictFormatAProof
import ProductionWirelessValidatorProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wireless_mbus_link_layer
open FormatAValidationMath

namespace ProductionWirelessValidator

noncomputable abbrev compatibleOutcome (data : Slice U8) :=
  validateCompatible WirelessCrc.checksum data.val

theorem strict_exact (data : Slice U8) (output : Option FormatAFrame) :
    FormatAFrame.new_strict data = ok output ↔
      ProductionFormatA.agrees data (compatibleOutcome data) output := by
  apply ProductionFormatA.strict_exact data _ output (by rfl)
  · simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      TrustedRustStdModel.option_never_discriminant_zero, core.intrinsics.assume, TrustedRustStdModel.assume]
  · intro _
    exact exact_acceptance data

theorem strict_requires_geometry (data : Slice U8)
    (ineligible : ¬∃ declared, data.val.head? = some declared ∧ ProductionFormatA.geometry data.val declared) :
    FormatAFrame.new_strict data = ok none := by
  apply (strict_exact data none).2
  rintro ⟨declared, head, shape, _⟩
  exact ineligible ⟨declared, head, shape⟩

theorem strict_accepts_integrity (data : Slice U8) (frame : FormatAFrame)
    (returned : FormatAFrame.new_strict data = ok (some frame)) :
    frame.data = data ∧ frame.length.val = data.val[0]!.val + 1 ∧
      compatibleOutcome data = some () := by
  have checked := (strict_exact data (some frame)).1 returned
  obtain ⟨⟨_, _, _, accepted⟩, bytes, length⟩ := checked
  exact ⟨bytes, length, accepted⟩

private theorem all_blocks (checksum : Checksum) (input : List (List U8))
    (checked : checkBlocks checksum input = some ()) :
    ∀ block ∈ input, checkBlock checksum block = some () := by
  induction input with
  | nil => simp
  | cons first rest induction =>
    cases block : checkBlock checksum first with
    | none => simp [checkBlocks, block] at checked
    | some result =>
      cases result
      have tail : checkBlocks checksum rest = some () := by simpa [checkBlocks, block] using checked
      intro member found
      rcases List.mem_cons.mp found with rfl | later
      · exact block
      · exact induction tail member later

theorem strict_checks_every_crc (data : Slice U8) (frame : FormatAFrame)
    (returned : FormatAFrame.new_strict data = ok (some frame)) :
    matchesCrc WirelessCrc.checksum (data.val.take 10) ((data.val.drop 10).take 2) ∧
      ∀ block ∈ chunks18 (data.val.drop 12), checkBlock WirelessCrc.checksum block = some () := by
  have checked := (strict_exact data (some frame)).1 returned
  obtain ⟨⟨declared, head, shape, accepted⟩, _, _⟩ := checked
  have long : 12 ≤ data.val.length := by
    rw [shape.2, ProductionFormatA.wireSize]
    have minimum := shape.1
    omega
  have fits : 10 ≤ declared.val + 1 := by have minimum := shape.1; omega
  have geometry : data.val.length = wireSize (declared.val + 1) := shape.2
  have first : data.val[0]! = declared := by
    cases wire : data.val with
    | nil => simp [wire] at head
    | cons byte rest => simpa [wire] using head
  unfold compatibleOutcome validateCompatible at accepted
  rw [ite_eq_left long] at accepted
  split at accepted
  · rename_i good
    rw [first, ite_eq_left (show 10 ≤ declared.val + 1 ∧
      data.val.length = wireSize (declared.val + 1) from ⟨fits, geometry⟩)] at accepted
    exact ⟨good, all_blocks _ _ accepted⟩
  · contradiction

#print axioms strict_exact
#print axioms strict_requires_geometry
#print axioms strict_accepts_integrity
#print axioms strict_checks_every_crc

end ProductionWirelessValidator
