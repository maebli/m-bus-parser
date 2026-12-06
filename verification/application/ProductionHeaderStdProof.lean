import VifOnNumeric
import ProductionDifeStdProof
import ProductionRecordScanProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace ProductionHeaderStd

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem vife_len_exact : ProductionVifWire.ExactSizeLen := by
  first
  | exact True.intro
  | intro extensions
    simp [proof_vife_len,
      ValueInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorValueInformationFieldExtension.size_hint,
      massert]

theorem vif_scan_exact : ProductionVifWire.StandardScan := by
  intro data
  have verified := ProductionRecordScan.vife_find split_exact data 11#usize
  unfold ProductionVifWire.findTerminator
  cases returned : proof_vife_find data 11#usize with
  | div => simp [returned] at verified
  | vis _ _ => simp [returned] at verified
  | ret found =>
    rw [returned, spec_ok] at verified
    exact ⟨found, rfl, verified⟩

#print axioms vife_len_exact
#print axioms vif_scan_exact

end ProductionHeaderStd
