import ProductionExtensionTableRecordProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionVifeTransforms ProductionDifeRecord
open ProductionMetadataIterator ProductionRecordIterator
open ProductionExtensionTableRecord (Family)
open ProductionSignedRecord (Width)
open ProductionExtendedPrimaryRecord (unitView)

namespace ProductionAllExtensionTables

def Matches (family : Family) (raw : U8) : Prop :=
  raw = family.byte ∨ family = .main ∧ raw = 0x7D#u8

private theorem table_kind (family : Family) (raw : U8) (recognized : Matches family raw) :
    codingOf raw.val = family.coding := by
  rcases recognized with rfl | ⟨rfl, rfl⟩
  · cases family <;> rfl
  · rfl

theorem all_heads (family : Family) (raw : U8) (first second : Option U8) (recognized : Matches family raw) :
    head_vif_info ⟨raw⟩ first second ⦃ ProductionVifHead.TableHeadSafe ⦄ := by
  rcases recognized with rfl | ⟨rfl, rfl⟩
  · cases family
    · rw [main_head_dispatch _ _ _ (by decide)]
      exact ProductionVifHead.main_table first second
    · rw [show Family.alternate.byte = 251#u8 from rfl, alternate_head_dispatch]
      exact ProductionVifHead.alternate_table first
  · rw [main_head_dispatch _ _ _ (by decide)]
    exact ProductionVifHead.main_table first second

def selected (family : Family) (raw : U8) (extensions : List U8) : ProductionNonmetricRows.Adjusted :=
  let modifiers := orthogonalBytes family.coding extensions
  if marker modifiers.length false modifiers then
    ProductionNonmetricRows.candidates family.coding raw extensions.head?
  else none

def expectedUnits (family : Family) (raw : U8) (extensions : List U8) (row : VifInfo) : List (UnitName × Int) :=
  ((selected family raw extensions).map Prod.fst).getD (unitView row.units.val)

def expectedExponents (family : Family) (raw : U8) (extensions : List U8) (row : VifInfo) : Int × Int :=
  let modifiers := orthogonalBytes family.coding extensions
  let adjusted := ProductionVifeRows.foldAdjustments modifiers.length false modifiers (row.scale.val, row.offset.val)
  (adjusted.1 + ((selected family raw extensions).map Prod.snd).getD 0, adjusted.2)

def Agrees (family : Family) (raw : U8) (extensions : List U8) (row : VifInfo) (value : ValueInformation) : Prop :=
  value.head_labels = row.labels ∧ unitView value.head_units.val = expectedUnits family raw extensions row ∧
    value.orthogonal.val = orthogonalBytes family.coding extensions ∧
    (value.decimal_scale_exponent.val, value.decimal_offset_exponent.val) = expectedExponents family raw extensions row

def TableValue (family : Family) (raw : U8) (extensions : List U8) (value : ValueInformation) : Prop :=
  ∃ row, head_vif_info ⟨raw⟩ extensions.head? extensions[1]? = ok (.Ok row) ∧ Agrees family raw extensions row value

private theorem adjusted_metadata (family : Family) (raw : U8) (extensions : List U8)
    (modifiers : Slice U8) (tail : modifiers.val = orthogonalBytes family.coding extensions)
    (limited : modifiers.val.length ≤ 10) (row : VifInfo)
    (lookup : head_vif_info ⟨raw⟩ extensions.head? extensions[1]? = ok (.Ok row)) :
    proof_extended_metadata family.coding raw extensions.head? ⟨modifiers, false⟩ row ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok value => Agrees family raw extensions row value ⦄ := by
  obtain ⟨scale, offset, units, foldRan, unitsRan, total⟩ :=
    extended_returns ProductionHeaderStd.split_exact ProductionIteratorStd.nonmetric_option_exact
      ProductionVifHead.head_bounds family.coding raw extensions.head? extensions[1]? ⟨modifiers, false⟩ row lookup limited
  have safe := ProductionVifHead.head_bounds _ _ _ row lookup
  have folded := ProductionVifeRows.bounded_fold_exact ProductionHeaderStd.split_exact modifiers limited
    row.scale row.offset safe.1 safe.2
  change proof_vife_fold modifiers false (row.scale, row.offset) modifiers.len = ok (scale, offset) at foldRan
  rw [foldRan, spec_ok, tail] at folded
  simp at folded
  have unitsChecked := ProductionNonmetricRows.selected_units ProductionIteratorStd.nonmetric_option_exact
    ProductionHeaderStd.split_exact family.coding raw extensions.head? modifiers
  rw [unitsRan, spec_ok, tail] at unitsChecked
  change ProductionNonmetricRows.view units = selected family raw extensions at unitsChecked
  apply spec_mono (extended_metadata family.coding raw extensions.head? ⟨modifiers, false⟩ row
    scale offset units foldRan unitsRan total)
  intro result checked
  cases result with
  | Err error => cases units <;> contradiction
  | Ok value =>
    cases units with
    | none =>
      change value = assemble row row.units modifiers scale offset at checked
      subst value
      have unselected : selected family raw extensions = none := unitsChecked.symm
      simp [Agrees, assemble, tail, expectedUnits, unselected, expectedExponents, ← folded]
    | some pair =>
      obtain ⟨alternate, delta⟩ := pair
      change value.head_labels = row.labels ∧ value.head_units = alternate ∧ value.orthogonal = modifiers ∧
        value.decimal_offset_exponent = offset ∧ value.decimal_scale_exponent.val = scale.val + delta.val at checked
      obtain ⟨labels, units, chain, offsetExact, scaleExact⟩ := checked
      have chosen : selected family raw extensions = some (unitView alternate.val, delta.val) := unitsChecked.symm
      simp [Agrees, labels, units, chain, tail, expectedUnits, chosen, offsetExact, scaleExact,
        expectedExponents, ← folded]

theorem metadata_exact (family : Family) (raw : U8) (extensions : Option (Slice U8))
    (recognized : Matches family raw)
    (nonempty : ∀ actual, extensions = some actual → actual.val ≠ [])
    (bounded : (chainBytes extensions).length ≤ 10) :
    convert ⟨⟨raw⟩, extensions, none⟩ ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok value => TableValue family raw (chainBytes extensions) value ⦄ := by
  let bytes := chainBytes extensions
  have code := table_kind family raw recognized
  have clone : core.option.Option.Insts.CoreCloneClone.clone
      ValueInformationFieldExtensions.Insts.CoreCloneClone extensions = ok extensions := by
    cases extensions <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
      ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
  have sourceBytes : (extensions.getD (Array.to_slice (Std.Array.empty U8))).val = bytes := by
    cases extensions <;> rfl
  have peek := prefix_exact ProductionIteratorStd.first_exact ProductionIteratorStd.copied_exact extensions
  rw [sourceBytes] at peek
  have noMissing : proof_missing_first family.coding (core.option.Option.is_some extensions)
      (core.option.Option.is_none bytes.head?) = ok false := by
    cases opts : extensions with
    | none => cases family <;> simp [proof_missing_first, Family.coding, core.option.Option.is_some]
    | some actual =>
      have present := nonempty actual opts
      have wire : bytes = actual.val := by simp [bytes, chainBytes, opts]
      have first : bytes.head? ≠ none := List.head?_eq_none_iff.not.mpr (by rwa [wire])
      cases found : bytes.head? with
      | none => contradiction
      | some byte =>
        cases family <;> simp [proof_missing_first, Family.coding, core.option.Option.is_some,
          core.option.Option.is_none]
  change proof_missing_first family.coding extensions.isSome bytes.head?.isNone = ok false at noMissing
  obtain ⟨modifiers, selectedModifiers, modifierBytes⟩ :=
    orthogonal_exact ProductionHeaderStd.split_exact ProductionIteratorStd.vif_option_exact family.coding extensions
  have modifierWire : modifiers.val = orthogonalBytes family.coding bytes := by
    simpa only [sourceBytes] using modifierBytes
  have headChecked := all_heads family raw bytes.head? bytes[1]? recognized
  simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
    coding_exact, code, clone, bind_ok, peek, ValueInformationField.Insts.CoreCloneClone.clone, lift]
  change (do
    let missing ← proof_missing_first family.coding extensions.isSome bytes.head?.isNone
    if missing then ok (.Err .DataTooShort) else
      let head ← head_vif_info ⟨raw⟩ bytes.head? bytes[1]?
      let branch ← core.result.Result.Insts.CoreOpsTry.branch head
      match branch with
      | .Continue row =>
        let chain ← orthogonal_chain family.coding extensions
        let empty ← core.slice.Slice.is_empty chain
        if empty then ok (.Ok (assemble row row.units chain row.scale row.offset))
        else proof_extended_metadata family.coding raw bytes.head? ⟨chain, false⟩ row
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ValueInformation (core.convert.FromSame DataInformationError) residual) ⦃ _ ⦄
  rw [noMissing, bind_ok]
  simp only [Bool.false_eq_true, ite_false]
  cases lookup : head_vif_info ⟨raw⟩ bytes.head? bytes[1]? with
  | div => simp [lookup] at headChecked
  | vis _ _ => simp [lookup] at headChecked
  | ret outcome =>
    rw [lookup, spec_ok] at headChecked
    cases outcome with
    | Err error => contradiction
    | Ok row =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, selectedModifiers]
      by_cases empty : modifiers.val = []
      · have tailEmpty : orthogonalBytes family.coding bytes = [] := modifierWire.symm.trans empty
        have exact : Agrees family raw bytes row (assemble row row.units modifiers row.scale row.offset) := by
          simp [Agrees, assemble, modifierWire, expectedUnits, selected, tailEmpty,
            marker, expectedExponents, ProductionVifeRows.foldAdjustments]
        have witnessed : TableValue family raw bytes (assemble row row.units modifiers row.scale row.offset) :=
          ⟨row, lookup, exact⟩
        simpa [core.slice.Slice.is_empty, empty, spec_ok, assemble] using witnessed
      · have limited : modifiers.val.length ≤ 10 := by
          rw [modifierWire]
          cases family <;>
            simpa only [Family.coding, orthogonalBytes, List.length_drop] using
              Nat.le_trans (Nat.sub_le bytes.length (orthogonalDrop _ bytes)) bounded
        simp [core.slice.Slice.is_empty, empty]
        apply spec_mono (adjusted_metadata family raw bytes modifiers modifierWire limited row lookup)
        intro result checked
        cases result with
        | Err error => contradiction
        | Ok value => exact (show TableValue family raw bytes value from ⟨row, lookup, checked⟩)

private theorem decoded_table (family : Family) (raw : U8) (extensions : List U8)
    (recognized : Matches family raw) (block : ValueInformationBlock)
    (head : block.value_information.data = raw) (chain : chainBytes block.value_information_extension = extensions)
    (nonempty : ∀ actual, block.value_information_extension = some actual → actual.val ≠ [])
    (noText : block.plaintext_vife = none) (bounded : extensions.length ≤ 10) :
    ∃ decoded, ProductionProcessedHeader.values block = ok (.Ok decoded) ∧ TableValue family raw extensions decoded := by
  rcases block with ⟨⟨byte⟩, ext, text⟩
  change byte = raw at head
  change text = none at noText
  subst byte
  subst text
  have checked := metadata_exact family raw ext recognized nonempty (by simpa only [chain] using bounded)
  change ProductionProcessedHeader.values ⟨⟨raw⟩, ext, none⟩ ⦃ _ ⦄ at checked
  cases result : ProductionProcessedHeader.values ⟨⟨raw⟩, ext, none⟩ with
  | div => simp [result] at checked
  | vis _ _ => simp [result] at checked
  | ret outcome =>
    rw [result, spec_ok] at checked
    cases outcome with
    | Err error => contradiction
    | Ok value => exact ⟨value, rfl, by simpa only [chain] using checked⟩

private theorem table_flags (family : Family) (raw : U8) (recognized : Matches family raw) :
    raw.val % 128 ≠ 124 ∧ (raw.val % 128 ≠ 108 ∧ raw.val % 128 ≠ 109) := by
  rcases recognized with rfl | ⟨rfl, rfl⟩
  · cases family <;> decide
  · decide

def Reading (family : Family) (diff raw : U8) (dife vife field : List U8)
    (order : Bool) (record : DataRecord) : Prop :=
  ReadingWith (TableValue family raw vife) diff raw dife vife field order record

theorem next_table (input : Slice U8) (order : Bool) (width : Width) (family : Family) (diff raw : U8)
    (dife vife field tail : List U8)
    (wire : input.val = wireBytes diff raw dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : WireChain raw vife) (recognized : Matches family raw) (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading family diff raw dife vife field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + vife.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ :=
  next_with_value_metadata input order width diff raw dife vife field tail wire low difValid vifValid
    (table_flags family raw recognized).1 (table_flags family raw recognized).2 (TableValue family raw vife)
    (decoded_table family raw vife recognized) fieldSize

theorem complete_table (ascii : ProductionVifWire.AsciiLaw) (block : UserDataBlock)
    (input : Slice U8) (order : Bool) (width : Width) (family : Family) (diff raw : U8)
    (dife vife field tail : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : input.val = wireBytes diff raw dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : WireChain raw vife) (recognized : Matches family raw) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      Reading family diff raw dife vife field order record ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  complete_with_value_metadata ascii block input order width diff raw dife vife field tail selected wire
    low difValid vifValid (table_flags family raw recognized).1 (table_flags family raw recognized).2
    (TableValue family raw vife) (decoded_table family raw vife recognized) fieldSize

theorem complete_clear_long_table (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (family : Family) (diff raw : U8)
    (dife vife field tail : List U8) (clear : header.is_encrypted = ok false)
    (wire : input.val = wireBytes diff raw dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (vifValid : WireChain raw vife) (recognized : Matches family raw) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      Reading family diff raw dife vife field header.lsb_order record ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_table ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input header.lsb_order width family diff raw dife vife field tail _ wire low difValid vifValid recognized fieldSize
  rw [selects_records]
  simp [selection, clear]

def NestedHeadAs (labels : List ValueLabel) (units : List (UnitName × Int)) (headScale : Int)
    (row : VifInfo) : Prop :=
  row.labels.val = labels ∧ unitView row.units.val = units ∧ row.scale.val = headScale ∧ row.offset.val = 0

def NestedValueAs (labels : List ValueLabel) (units : List (UnitName × Int)) (headScale : Int)
    (first : U8) (incoming : List U8) (value : ValueInformation) : Prop :=
  let modifiers := orthogonalBytes .MainVIFExtension (first :: incoming)
  value.head_labels.val = labels ∧
    unitView value.head_units.val = units ∧ value.orthogonal.val = modifiers ∧
    (value.decimal_scale_exponent.val, value.decimal_offset_exponent.val) =
      ProductionVifeRows.foldAdjustments modifiers.length false modifiers (headScale, 0)

theorem nested_value_as (first : U8) (modifiers : List U8) (value : ValueInformation)
    {labels : List ValueLabel} {units : List (UnitName × Int)} {headScale : Int}
    (headSpec : head_vif_info ⟨0xFD#u8⟩ (some first) modifiers.head? ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok row => NestedHeadAs labels units headScale row ⦄)
    (verified : TableValue .main 0xFD#u8 (first :: modifiers) value) :
    NestedValueAs labels units headScale first modifiers value := by
  obtain ⟨row, lookup, agreement⟩ := verified
  have checked := headSpec
  simp only [List.head?_cons, List.getElem?_cons_succ, ← List.head?_eq_getElem?] at lookup
  rw [lookup, spec_ok] at checked
  obtain ⟨labels, units, scale, offset⟩ := checked
  obtain ⟨sameLabels, sameUnits, retained, exponent⟩ := agreement
  have noAlternate : selected .main 0xFD#u8 (first :: modifiers) = none := by
    simp only [selected, Family.coding, ProductionNonmetricRows.candidates]
    exact ite_self _
  refine ⟨(congrArg Slice.val sameLabels).trans labels, ?_, retained, ?_⟩
  · simpa [expectedUnits, noAlternate, units] using sameUnits
  · simpa [expectedExponents, noAlternate, Family.coding, scale, offset] using exponent

theorem next_nested_as (input : Slice U8) (order : Bool) (width : Width) (diff first : U8)
    (dife modifiers field tail : List U8)
    (wire : input.val = wireBytes diff 0xFD#u8 dife (first :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (valid : WireChain 0xFD#u8 (first :: modifiers))
    (fieldSize : field.length = width.size.val)
    {labels : List ValueLabel} {units : List (UnitName × Int)} {headScale : Int}
    (headSpec : head_vif_info ⟨0xFD#u8⟩ (some first) modifiers.head? ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok row => NestedHeadAs labels units headScale row ⦄) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧
        ReadingWith (NestedValueAs labels units headScale first modifiers) diff 0xFD#u8 dife (first :: modifiers) field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + (first :: modifiers).length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  apply spec_mono (next_table input order width .main diff 0xFD#u8 dife (first :: modifiers) field tail wire low
    difValid valid (Or.inl rfl) fieldSize)
  rintro _ ⟨record, after, returned, ⟨reading, raw, numeric, metadata, dif, vif, observed, exact⟩, suffix⟩
  exact ⟨record, after, returned,
    ⟨reading, raw, numeric, metadata, dif, vif, observed, nested_value_as first modifiers metadata headSpec exact⟩, suffix⟩

def EmptyTable (value : ValueInformation) : Prop :=
  value.head_labels.val = [] ∧ value.head_units.val = [] ∧ value.orthogonal.val = [] ∧
    value.decimal_scale_exponent.val = 0 ∧ value.decimal_offset_exponent.val = 0

theorem unextended_main_value (value : ValueInformation)
    (verified : TableValue .main 0x7D#u8 [] value) : EmptyTable value := by
  obtain ⟨row, lookup, labels, units, chain, scale⟩ := verified
  have emptyHead : head_vif_info ⟨0x7D#u8⟩ none none = ok (.Ok VifInfo.EMPTY) := by
    rw [main_head_dispatch _ _ _ (by decide)]
    rfl
  change head_vif_info ⟨0x7D#u8⟩ none none = ok (.Ok row) at lookup
  rw [emptyHead] at lookup
  have same := core.result.Result.Ok.inj (Result.ok_injective lookup)
  subst row
  have noUnits : value.head_units.val = [] := by
    simpa [expectedUnits, selected, VifInfo.EMPTY, unitView, marker, Array.val_to_slice,
      Std.Array.empty, orthogonalBytes, Family.coding] using units
  have exponents : value.decimal_scale_exponent.val = 0 ∧ value.decimal_offset_exponent.val = 0 := by
    simpa [expectedExponents, selected, VifInfo.EMPTY, marker, ProductionVifeRows.foldAdjustments,
      orthogonalBytes, Family.coding] using scale
  exact ⟨by simp [labels, VifInfo.EMPTY, Std.Array.empty], noUnits,
    by simpa [orthogonalBytes, Family.coding] using chain, exponents⟩

theorem next_unextended_main (input : Slice U8) (order : Bool) (width : Width) (diff : U8)
    (dife field tail : List U8)
    (wire : input.val = wireBytes diff 0x7D#u8 dife [] (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧
        ReadingWith EmptyTable diff 0x7D#u8 dife [] field order record ∧
        after.data = input ∧ after.msb_first = order ∧ after.offset.val = 2 + dife.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  apply spec_mono (next_table input order width .main diff 0x7D#u8 dife [] field tail wire low difValid
    (by simp [WireChain]) (Or.inr ⟨rfl, rfl⟩) fieldSize)
  rintro _ ⟨record, after, returned, ⟨reading, raw, numeric, metadata, dif, vif, observed, exact⟩,
    bytes, direction, cursor, suffix⟩
  exact ⟨record, after, returned,
    ⟨reading, raw, numeric, metadata, dif, vif, observed, unextended_main_value metadata exact⟩,
    bytes, direction, cursor, suffix⟩

#print axioms all_heads
#print axioms metadata_exact
#print axioms next_table
#print axioms complete_table
#print axioms complete_clear_long_table
#print axioms nested_value_as
#print axioms next_nested_as
#print axioms unextended_main_value
#print axioms next_unextended_main

end ProductionAllExtensionTables
