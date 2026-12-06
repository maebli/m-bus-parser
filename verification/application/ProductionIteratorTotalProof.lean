import ProductionOrdinaryRecordProof
import ProductionIteratorClosureProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionVifMetadataPath

namespace ProductionIteratorTotal

theorem next_returns
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (count : ProductionDib.CountLaw) (difLen : ProductionRawHeader.ExactSizeLen)
    (scan : ProductionVifWire.StandardScan) (ascii : ProductionVifWire.AsciiLaw)
    (vifLen : ProductionVifWire.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (state : DataRecords) (valid : state.offset.val ≤ state.data.val.length) :
    next state ⦃ fun (item, after) => ReturnBounds state after item ⦄ := by
  obtain ⟨⟨item, after⟩, returned, _⟩ := ProductionIteratorClosure.result_exists (ProductionIteratorClosure.next_closes splitFirst (by
    intro state inside ordinary
    apply spec_mono (ProductionOrdinaryRecord.next_decoded split empty firstByte copied
      splitFirst optionTry branch count difLen scan ascii vifLen splitLabel optionLabel
      state inside ordinary)
    intro _ _
    trivial) state)
  rw [returned, spec_ok]
  exact next_return_bounds state after item valid returned

private theorem mode_returns (byte : U8) :
    m_bus_core.SecurityMode.from_bits byte ⦃ _ => True ⦄ := by
  simp only [m_bus_core.SecurityMode.from_bits, lift, bind_ok]
  generalize byte &&& 31#u8 = masked
  obtain ⟨⟨n⟩⟩ := masked
  change Fin 256 at n
  fin_cases n <;> exact (spec_ok _).mpr trivial

private theorem header_flag_returns (header : ShortTplHeader) :
    header.is_encrypted ⦃ _ => True ⦄ := by
  unfold ShortTplHeader.is_encrypted m_bus_core.ConfigurationField.is_encrypted
    m_bus_core.ConfigurationField.security_mode
  step
  simp only [lift, bind_ok]
  apply spec_bind (mode_returns _)
  intro mode _
  cases mode <;> try exact (spec_ok _).mpr trivial
  simp only [m_bus_core.ConfigurationField.mode_specific_lower, lift, bind_ok]
  step

private theorem link_flag_returns (link : Option extended_link_layer.ExtendedLinkLayer) :
    linkEncrypted link ⦃ _ => True ⦄ := by
  rw [link_encryption_exact]
  exact (spec_ok _).mpr trivial

theorem selection_returns (block : UserDataBlock) :
    selection block ⦃ result => ∀ state, result = some state → state.offset = 0#usize ⦄ := by
  cases block <;> simp only [selection]
  all_goals try simp [spec_ok]
  case VariableDataStructureWithShortTplHeader =>
    apply spec_bind (link_flag_returns _)
    intro encrypted _
    cases encrypted
    · simp only [Bool.false_eq_true, ite_false]
      apply spec_bind (header_flag_returns _)
      intro flag _
      cases flag <;> simp [spec_ok]
    · simp [spec_ok]
  case VariableDataStructureWithLongTplHeader =>
    apply spec_bind (header_flag_returns _)
    intro flag _
    cases flag <;> simp [spec_ok]

theorem first_returns
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (count : ProductionDib.CountLaw) (difLen : ProductionRawHeader.ExactSizeLen)
    (scan : ProductionVifWire.StandardScan) (ascii : ProductionVifWire.AsciiLaw)
    (vifLen : ProductionVifWire.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (block : UserDataBlock) :
    readFirst block ⦃ result =>
      (result = none ∧ selection block = ok none) ∨
      ∃ state entry, selection block = ok (some state) ∧ result = some entry ∧
        ReturnBounds state entry.2 entry.1 ⦄ := by
  obtain ⟨possible, selected, zero⟩ := ProductionIteratorClosure.result_exists (selection_returns block)
  cases possible with
  | none => rw [read_first_none block selected, spec_ok]; exact Or.inl ⟨rfl, selected⟩
  | some state =>
    have valid : state.offset.val ≤ state.data.val.length := by rw [zero state rfl]; simp
    apply spec_mono (read_first block state selected _
      (next_returns split empty firstByte copied splitFirst optionTry branch count difLen scan ascii vifLen
        splitLabel optionLabel state valid))
    rintro result ⟨entry, exactEntry, bounds⟩
    exact Or.inr ⟨state, entry, selected, exactEntry, bounds⟩

#print axioms first_returns

#print axioms next_returns

end ProductionIteratorTotal
