import ProductionRawHeaderTotalProof
import ProcessedOnFormatMessage
import VifHeadOnFormat

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.value_information

namespace ProductionRecordHeaderTotal

noncomputable abbrev rawHeader := ProductionHeaderExtension.headerParse
noncomputable abbrev processHeader := ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

def MetadataReturns (input : Slice U8) : Prop :=
  ∀ raw, rawHeader input = ok (.Ok raw) → ∃ metadata, processHeader raw = ok metadata

private theorem empty_residual (α : Type) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual α none = ok none := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    core.intrinsics.assume, TrustedRustStdModel.assume,
    TrustedRustStdModel.option_never_discriminant_zero]

private theorem copied_exact : ProductionVifMetadataPath.CopiedLaw := by
  intro item
  cases item <;> rfl

private theorem option_try_exact : ProductionVifMetadataPath.OptionTryLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · exact empty_residual _

private theorem option_branch_exact : ProductionNonmetricRows.OptionBranchLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · exact empty_residual _

private theorem split_agrees : ProductionDifeScan.SliceFirst := by
  intro bytes
  rw [ProductionHeaderStd.split_exact]
  cases wire : bytes.val <;> simp [spec_ok, wire]

theorem metadata_returns (input : Slice U8) : MetadataReturns input := by
  intro raw decoded
  apply ProductionProcessedHeader.returns_for split_agrees (empty_residual _) raw
  intro vif present
  apply ProductionVifHead.metadata_with_head (fun _ => rfl) copied_exact
    ProductionHeaderStd.split_exact option_try_exact option_branch_exact vif
  intro extension presentExtension
  simpa [presentExtension, ProductionRawHeader.extSize] using
    (ProductionHeaderExtension.raw_extension_bounds input raw decoded).2 vif present

#print axioms metadata_returns

end ProductionRecordHeaderTotal
