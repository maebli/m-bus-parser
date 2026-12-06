import ProductionDifeRecordProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionVifeTransforms ProductionDifeRecord ProductionMetadataIterator
open ProductionSignedRecord (Width)
open ProductionExtendedPrimaryRecord (unitView Terminated)

namespace ProductionExtensionTableRecord

inductive Family
  | main | alternate

def Family.byte : Family → U8
  | .main => 0xFD#u8
  | .alternate => 0xFB#u8

def Family.coding : Family → ValueInformationCoding
  | .main => .MainVIFExtension
  | .alternate => .AlternateVIFExtension

def Family.supports (family : Family) (first : U8) : Prop :=
  first.val % 128 ≤ match family with | .main => 7 | .alternate => 5

def Family.labels (family : Family) (first : U8) : List ValueLabel :=
  match family with
  | .main => [if first.val % 128 ≤ 3 then .Credit else .Debit]
  | .alternate => [if first.val % 128 ≤ 1 then .Energy
      else if first.val % 128 ≤ 3 then .ReactiveEnergy else .ApparentEnergy]

def Family.units (family : Family) (first : U8) : List (UnitName × Int) :=
  match family with
  | .main => [(.LocalMoneyCurrency, 1)]
  | .alternate => [(if first.val % 128 ≤ 1 then .Watt
      else if first.val % 128 ≤ 3 then .ReactiveWatt else .ApparentWatt, 1), (.Hour, 1)]

def Family.scale (family : Family) (first : U8) : Int :=
  match family with
  | .main => (first.val % 4 : Int) - 3
  | .alternate => (if first.val % 128 ≤ 1 then 5 else 3) + (first.val % 2 : Int)

def HeadAgrees (family : Family) (first : U8) (row : VifInfo) : Prop :=
  row.labels.val = family.labels first ∧ unitView row.units.val = family.units first ∧
    row.scale.val = family.scale first ∧ row.offset.val = 0

private theorem cast_exact (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val :=
  (spec_ok (UScalar.hcast .Isize byte)).mp (UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac))

private theorem mask3 (byte : U8) : (byte &&& 3#u8).val = byte.val % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 2

private theorem mask_literal (bits : BitVec 8) : (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

private theorem mask_bound (n : Nat) : ((n &&& 3 : Nat) : Int) ≤ Isize.max + 3 := by
  have available : 0 ≤ Isize.max := by scalar_tac
  have bounded := Nat.and_le_right (n := n) (m := 3)
  omega

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem head_exact (family : Family) (first : U8) (second : Option U8) (admitted : family.supports first) :
    head_vif_info ⟨family.byte⟩ (some first) second ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok row => HeadAgrees family first row ⦄ := by
  obtain ⟨⟨raw⟩⟩ := first
  change Fin 256 at raw
  cases family
  · rw [main_head_dispatch _ _ _ (by decide)]
    fin_cases raw
    all_goals simp +decide [Family.supports] at admitted
    all_goals
      simp +decide [proof_main_head, proof_main_head_0, lift, UScalar.le_equiv, UScalar.lt_equiv,
        HeadAgrees, Family.labels, Family.units, Family.scale, VifInfo.EMPTY, Array.val_to_slice,
        Array.make, unitView, cast_exact, spec_ok]
    all_goals
      step
      all_goals
        simp_all +decide [cast_exact, mask3, Array.from, Array.val_to_slice, Slice.val, spec_ok]
      all_goals first
        | exact ⟨rfl, _, rfl, rfl, rfl⟩
        | exact mask_bound _
        | scalar_tac
  · rw [show Family.alternate.byte = 251#u8 from rfl, alternate_head_dispatch]
    fin_cases raw
    all_goals simp +decide [Family.supports] at admitted
    all_goals
      simp +decide [proof_alternate_head, proof_alternate_head_0, lift, UScalar.le_equiv, UScalar.lt_equiv,
        HeadAgrees, Family.labels, Family.units, Family.scale, VifInfo.EMPTY, Array.val_to_slice,
        Array.make, Array.from, unitView, spec_ok, mask_literal]
    all_goals exact ⟨rfl, rfl⟩

def TableAgrees (family : Family) (first : U8) (modifiers : List U8) (value : ValueInformation) : Prop :=
  value.head_labels.val = family.labels first ∧ unitView value.head_units.val = family.units first ∧
    value.orthogonal.val = modifiers ∧ (value.decimal_scale_exponent.val, value.decimal_offset_exponent.val) =
      ProductionVifeRows.foldAdjustments modifiers.length false modifiers (family.scale first, 0)

private theorem no_alternate_units (family : Family) (first : U8) (admitted : family.supports first) :
    ProductionNonmetricRows.candidates family.coding family.byte (some first) = none := by
  cases family
  · rfl
  · have upper : first.val % 128 ≤ 5 := admitted
    have outside : ¬ (116 ≤ first.val % 128 ∧ first.val % 128 ≤ 119) := by omega
    simp [Family.coding, ProductionNonmetricRows.candidates, ProductionNonmetricRows.alternate, outside]

private theorem folded_metadata (family : Family) (first : U8) (second : Option U8)
    (admitted : family.supports first) (chain : Slice U8) (limited : chain.val.length ≤ 10)
    (row : VifInfo) (head : HeadAgrees family first row)
    (lookup : head_vif_info ⟨family.byte⟩ (some first) second = ok (.Ok row)) :
    proof_extended_metadata family.coding family.byte (some first) ⟨chain, false⟩ row ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok value => TableAgrees family first chain.val value ⦄ := by
  obtain ⟨scale, offset, units, foldRan, unitsRan, total⟩ :=
    extended_returns ProductionHeaderStd.split_exact ProductionIteratorStd.nonmetric_option_exact
      ProductionVifHead.head_bounds family.coding family.byte (some first) second ⟨chain, false⟩ row lookup limited
  have safe := ProductionVifHead.head_bounds _ _ _ row lookup
  have folded := ProductionVifeRows.bounded_fold_exact ProductionHeaderStd.split_exact chain limited
    row.scale row.offset safe.1 safe.2
  change proof_vife_fold chain false (row.scale, row.offset) chain.len = ok (scale, offset) at foldRan
  rw [foldRan, spec_ok] at folded
  have unitsChecked := ProductionNonmetricRows.selected_units ProductionIteratorStd.nonmetric_option_exact
    ProductionHeaderStd.split_exact family.coding family.byte (some first) chain
  rw [unitsRan, spec_ok, no_alternate_units family first admitted] at unitsChecked
  have noUnits : units = none := by
    cases units <;> simp [ProductionNonmetricRows.view] at unitsChecked ⊢
  subst units
  apply spec_mono (extended_metadata family.coding family.byte (some first) ⟨chain, false⟩ row
    scale offset none foldRan unitsRan total)
  intro result checked
  cases result with
  | Err error => contradiction
  | Ok value =>
    change value = assemble row row.units chain scale offset at checked
    subst value
    obtain ⟨labels, units, scaleExact, offsetExact⟩ := head
    exact ⟨labels, units, rfl, by simpa [assemble, scaleExact, offsetExact] using folded⟩

private theorem dropped_chain (family : Family) (extensions : Slice U8)
    (first : U8) (modifiers : List U8) (wire : extensions.val = first :: modifiers)
    (admitted : family.supports first) :
    ∃ chain, orthogonal_chain family.coding (some extensions) = ok chain ∧
      chain.val = extensions.val.drop 1 := by
  obtain ⟨chain, ran, bytes⟩ := orthogonal_exact ProductionHeaderStd.split_exact
    ProductionIteratorStd.vif_option_exact family.coding (some extensions)
  refine ⟨chain, ran, ?_⟩
  cases family with
  | alternate => simpa [Family.coding, orthogonalBytes, orthogonalDrop] using bytes
  | main =>
    have different : first ≠ 0xFD#u8 := by
      intro equal
      subst first
      simp [Family.supports] at admitted
    simpa [Family.coding, orthogonalBytes, orthogonalDrop, wire, different] using bytes

theorem metadata_exact (family : Family) (first : U8) (modifiers : List U8) (extensions : Slice U8)
    (admitted : family.supports first)
    (bytes : extensions.val = first :: modifiers) (bounded : modifiers.length ≤ 10) :
    convert ⟨⟨family.byte⟩, some extensions, none⟩ ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok value => TableAgrees family first modifiers value ⦄ := by
  have code : codingOf family.byte.val = family.coding := by cases family <;> rfl
  have clone : ValueInformationFieldExtensions.Insts.CoreCloneClone.clone extensions = ok extensions := by
    simp [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
  have peek := prefix_exact ProductionIteratorStd.first_exact ProductionIteratorStd.copied_exact (some extensions)
  change proof_vif_prefix (some extensions) = ok (extensions.val.head?, extensions.val[1]?) at peek
  have peeked : proof_vif_prefix (some extensions) = ok (some first, modifiers.head?) := by
    simpa [bytes, List.head?_eq_getElem?] using peek
  have noMissing : proof_missing_first family.coding true false = ok false := by
    cases family <;> simp [proof_missing_first, Family.coding]
  have looked := head_exact family first modifiers.head? admitted
  obtain ⟨chain, sliced, sliceWire⟩ := dropped_chain family extensions first modifiers bytes admitted
  have rawChain : chain.val = modifiers := by simp [bytes] at sliceWire; exact sliceWire
  simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
    coding_exact, code, core.option.Option.Insts.CoreCloneClone.clone, clone, bind_ok, peeked]
  simp [core.option.Option.is_some, core.option.Option.is_none, noMissing,
    ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone, lift]
  cases lookup : head_vif_info ⟨family.byte⟩ (some first) modifiers.head? with
  | div => simp [lookup] at looked
  | vis _ _ => simp [lookup] at looked
  | ret result =>
    rw [lookup, spec_ok] at looked
    cases result with
    | Err error => contradiction
    | Ok row =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, sliced]
      by_cases empty : chain.val = []
      · have noModifiers : modifiers = [] := rawChain.symm.trans empty
        have agrees : TableAgrees family first modifiers (assemble row row.units chain row.scale row.offset) := by
          obtain ⟨labels, units, scale, offset⟩ := looked
          simp [TableAgrees, assemble, labels, units, empty, noModifiers, ProductionVifeRows.foldAdjustments,
            scale, offset]
        simpa [core.slice.Slice.is_empty, empty, spec_ok, assemble] using agrees
      · simp [empty]
        have verified := folded_metadata family first modifiers.head? admitted chain
          (by rw [rawChain]; exact bounded) row looked lookup
        simpa only [rawChain] using verified

private theorem decoded_table (family : Family) (first : U8) (modifiers : List U8)
    (admitted : family.supports first) (block : ValueInformationBlock)
    (raw : block.value_information.data = family.byte)
    (extensions : chainBytes block.value_information_extension = first :: modifiers)
    (noText : block.plaintext_vife = none) (bounded : (first :: modifiers).length ≤ 10) :
    ∃ decoded, ProductionProcessedHeader.values block = ok (.Ok decoded) ∧
      TableAgrees family first modifiers decoded := by
  rcases block with ⟨⟨byte⟩, none | extensions, text⟩ <;>
    (change byte = family.byte at raw; change text = none at noText; subst byte; subst text)
  · contradiction
  · rename_i chain
    have bytes : chain.val = first :: modifiers := extensions
    have checked := metadata_exact family first modifiers chain admitted bytes
      (by simp only [List.length_cons] at bounded; omega)
    change ProductionProcessedHeader.values ⟨⟨family.byte⟩, some chain, none⟩ ⦃ _ ⦄ at checked
    cases result : ProductionProcessedHeader.values ⟨⟨family.byte⟩, some chain, none⟩ with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret value =>
      rw [result, spec_ok] at checked
      cases value with
      | Err error => contradiction
      | Ok value => exact ⟨value, rfl, checked⟩

def Reading (family : Family) (first : U8) (modifiers : List U8) (diff : U8) (dife field : List U8)
    (order : Bool) (record : DataRecord) : Prop :=
  ReadingWith (TableAgrees family first modifiers) diff family.byte dife (first :: modifiers) field order record

theorem next_table (input : Slice U8) (order : Bool) (width : Width) (family : Family) (diff first : U8)
    (dife modifiers field tail : List U8)
    (wire : input.val = wireBytes diff family.byte dife (first :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : Terminated (first :: modifiers)) (admitted : family.supports first) (fieldSize : field.length = width.size.val) :
    ProductionRecordIterator.next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading family first modifiers diff dife field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + (first :: modifiers).length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  apply next_with_value_metadata input order width diff family.byte dife (first :: modifiers) field tail wire
    low difValid (by cases family <;> exact vifValid) (by cases family <;> decide) (by cases family <;> decide)
    (TableAgrees family first modifiers) _ fieldSize
  intro block code bytes _ text bounded
  exact decoded_table family first modifiers admitted block code bytes text bounded

theorem complete_table (ascii : ProductionVifWire.AsciiLaw) (block : UserDataBlock)
    (input : Slice U8) (order : Bool) (width : Width) (family : Family) (diff first : U8)
    (dife modifiers field tail : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : input.val = wireBytes diff family.byte dife (first :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : Terminated (first :: modifiers)) (admitted : family.supports first) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      Reading family first modifiers diff dife field order record ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length := by
  apply complete_with_value_metadata ascii block input order width diff family.byte dife (first :: modifiers) field tail
    selected wire low difValid (by cases family <;> exact vifValid) (by cases family <;> decide) (by cases family <;> decide)
    (TableAgrees family first modifiers) _ fieldSize
  intro block code bytes _ text bounded
  exact decoded_table family first modifiers admitted block code bytes text bounded

theorem complete_clear_long_table (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (family : Family) (diff first : U8)
    (dife modifiers field tail : List U8) (clear : header.is_encrypted = ok false)
    (wire : input.val = wireBytes diff family.byte dife (first :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : Terminated (first :: modifiers)) (admitted : family.supports first) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      Reading family first modifiers diff dife field header.lsb_order record ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_table ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input header.lsb_order width family diff first dife modifiers field tail _ wire low difValid vifValid admitted fieldSize
  rw [selects_records]
  simp [selection, clear]

#print axioms head_exact
#print axioms metadata_exact
#print axioms next_table
#print axioms complete_table
#print axioms complete_clear_long_table

end ProductionExtensionTableRecord
