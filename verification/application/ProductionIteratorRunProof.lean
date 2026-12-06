import ProductionIteratorTotalProof
import ProductionIteratorRunCore

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open ProductionRecordIterator ProductionMetadataIterator ProductionVifMetadataPath
open ProductionIteratorTotal

namespace ProductionIteratorRun

theorem complete_run
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (count : ProductionDib.CountLaw) (difLen : ProductionRawHeader.ExactSizeLen)
    (scan : ProductionVifWire.StandardScan) (ascii : ProductionVifWire.AsciiLaw)
    (vifLen : ProductionVifWire.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (block : UserDataBlock) :
    block.data_records = ok none ∨
      ∃ start items final, block.data_records = ok (some start) ∧
        Run start items final ∧ final.data = start.data ∧ final.msb_first = start.msb_first ∧
        final.offset.val = start.data.val.length ∧ items.length ≤ start.data.val.length := by
  have selected := selection_returns block
  rw [selects_records]
  cases returned : selection block with
  | vis _ _ => simp [returned] at selected
  | div => simp [returned] at selected
  | ret elected =>
    cases elected with
    | none => exact Or.inl rfl
    | some start =>
      rw [returned, spec_ok] at selected
      have valid : start.offset.val ≤ start.data.val.length := by rw [selected start rfl]; simp
      obtain ⟨items, final, run⟩ := iterate
        (next_returns split empty firstByte copied splitFirst optionTry branch count difLen scan ascii vifLen
          splitLabel optionLabel) start valid
      obtain ⟨same, order, cursor, size⟩ := run_bounds valid run
      exact Or.inr ⟨start, items, final, rfl, run, same, order, cursor,
        size.trans (Nat.sub_le _ _)⟩

#print axioms complete_run

end ProductionIteratorRun
