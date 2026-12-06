import WiredFormatPaddingProof
import ProductionFormatVifTotalProof
import ProductionFormatValidationProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message compact

namespace ProductionWiredFormat

def descriptorCoverage (frame : FormatFrame) : Prop :=
  ∃ records last, ProductionFormatValidation.Prefix ⟨frame.descriptors⟩ records last ∧ last.remaining.val = [] ∧
    records.flatMap (fun record => record.raw_bytes.val) = frame.descriptors.val ∧
    records.length ≤ frame.descriptors.val.length

theorem descriptor_law : ProductionFormatFrame.DescriptorLaw ProductionFormatValidation.validDescriptors :=
  ProductionFormatValidation.validation_exact TrustedRustStdModel.slice_ascii_exact
    (fun bytes _ => ProductionDescriptors.metadata_returns bytes)

theorem accepted_partition (wire : List U8) (frame : FormatFrame)
    (agrees : ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors wire (.Ok frame)) :
    descriptorCoverage frame := by
  have valid := ProductionFormatFrame.accepted_descriptors _ _ _ agrees
  obtain ⟨flag, run⟩ := ProductionFormatValidation.run_exists TrustedRustStdModel.slice_ascii_exact
    (fun bytes _ => ProductionDescriptors.metadata_returns bytes) ⟨frame.descriptors⟩
  rw [ProductionFormatValidation.wire_agreement run] at valid
  subst flag
  exact ProductionFormatValidation.accepted_partition run

theorem application_payload (data : Slice U8) :
    ApplicationMessage.proof_message_payload .Format data ⦃ result =>
      ∃ decoded, ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors data.val decoded ∧
        (∀ frame, decoded = .Ok frame → descriptorCoverage frame) ∧
        result = (match decoded with
          | .Err error => .Err error
          | .Ok frame => .Ok (.Format frame)) ⦄ := by
  simp only [ApplicationMessage.proof_message_payload, ApplicationMessage.proof_format_payload]
  apply spec_bind (ProductionFormatFrame.parse_correct data _ descriptor_law ProductionFormatMessage.padding_exact)
  intro decoded agrees
  cases decoded with
  | Err error => exact (spec_ok _).mpr ⟨_, agrees, by simp, rfl⟩
  | Ok frame => exact (spec_ok _).mpr ⟨_, agrees, by
      intro accepted equal
      cases equal
      exact accepted_partition _ _ agrees, rfl⟩

#print axioms descriptor_law
#print axioms application_payload

end ProductionWiredFormat
