import ProductionIteratorRunProof
import ProductionHeaderStdProof
import ProductionDifeLengthProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information
open ProductionVifMetadataPath ProductionRecordLabels ProductionIteratorRun

namespace ProductionIteratorStd

open ProductionHeaderStd

theorem first_exact : SliceFirstLaw := fun _ => rfl

theorem copied_exact : CopiedLaw := by
  intro item
  cases item <;> rfl

private theorem empty_residual (α : Type) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual α none = ok none := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.intrinsics.assume, TrustedRustStdModel.assume, TrustedRustStdModel.option_never_discriminant_zero]

theorem vif_option_exact : OptionTryLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · exact empty_residual _

theorem nonmetric_option_exact : ProductionNonmetricRows.OptionBranchLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · exact empty_residual _

theorem label_option_exact : OptionLabelLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · exact empty_residual _

theorem dife_empty_exact : ProductionDifeScan.EmptyResidual := empty_residual _

theorem dife_split_exact (split : SplitFirstLaw) : ProductionDifeScan.SliceFirst := by
  intro bytes
  rw [split bytes]
  cases wire : bytes.val <;> simp [spec_ok, wire]

theorem complete_run
    (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) :
    block.data_records = ok none ∨
      ∃ start items final, block.data_records = ok (some start) ∧
        Run start items final ∧ final.data = start.data ∧ final.msb_first = start.msb_first ∧
        final.offset.val = start.data.val.length ∧ items.length ≤ start.data.val.length :=
  ProductionIteratorRun.complete_run (dife_split_exact split_exact) dife_empty_exact first_exact
    copied_exact split_exact vif_option_exact nonmetric_option_exact dife_count_exact ProductionDifeLength.dife_len_exact vif_scan_exact ascii
    vife_len_exact split_exact label_option_exact block

theorem ascii_exact : ProductionVifWire.AsciiLaw :=
  TrustedRustStdModel.slice_ascii_exact

theorem complete_run_with_scalar_ascii (block : UserDataBlock) :
    block.data_records = ok none ∨
      ∃ start items final, block.data_records = ok (some start) ∧
        Run start items final ∧ final.data = start.data ∧ final.msb_first = start.msb_first ∧
        final.offset.val = start.data.val.length ∧ items.length ≤ start.data.val.length :=
  complete_run ascii_exact block

#print axioms first_exact
#print axioms copied_exact
#print axioms vif_option_exact
#print axioms nonmetric_option_exact
#print axioms label_option_exact
#print axioms dife_empty_exact
#print axioms complete_run
#print axioms complete_run_with_scalar_ascii

end ProductionIteratorStd
