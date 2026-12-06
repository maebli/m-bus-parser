import ProductionMetadataIteratorProof
import HeaderExtensionOnIterator
import VifHeadOnIterator
import WholeFieldRecord
import ProductionRecordLabelsProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionMetadataIterator ProductionRecordIterator

namespace ProductionRecordVif

noncomputable abbrev processed := ProductionProcessedHeader.process

theorem wire_metadata_returns
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (data : Slice U8) (raw : RawDataRecordHeader)
    (header : ProductionConsumption.rawHeader data = ok (.Ok raw)) :
    ∃ metadata, processed raw = ok metadata := by
  apply ProductionProcessedHeader.returns_for split empty raw
  intro vif present
  apply ProductionVifHead.metadata_with_head firstByte copied splitFirst optionTry branch vif
  intro extension presentExtension
  simpa [presentExtension, ProductionRawHeader.extSize] using
    (ProductionHeaderExtension.raw_extension_bounds data raw header).2 vif present

theorem numeric_step_from_metadata
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (dif : DataInformation) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok size) (bounded : size.val ≤ (state.data.drop state.offset).val.length)
    (fixed :
      (ProductionIntegerPublic.fixedWidth (ProductionProcessedHeader.adjusted vib dif).data_field_coding).isSome = true ∨
      (ProductionBcd.fixedDigits (ProductionProcessedHeader.adjusted vib dif).data_field_coding).isSome = true) :
    next state ⦃ output =>
      (∃ value, convert vib = ok (.Ok value) ∧
        ProductionWholeFieldRecord.FieldStep state raw vib value dif size output) ∨
      (∃ error, convert vib = ok (.Err error) ∧
        StepResult state (.Err (.DataInformationError error)) (state.data.drop state.offset).len output) ⦄ := by
  have extensionBound :=
    (ProductionHeaderExtension.raw_extension_bounds (state.data.drop state.offset) raw header).2 vib present
  obtain ⟨result, returned⟩ :=
    ProductionVifHead.metadata_with_head firstByte copied splitFirst optionTry branch vib (by
      intro extension found
      simpa [found, ProductionRawHeader.extSize] using extensionBound)
  cases result with
  | Ok value =>
    apply spec_mono (ProductionWholeFieldRecord.fixed_numeric_step state inside ordinary raw vib value
      dif size header present returned decodedDif sized bounded fixed)
    intro output checked
    exact Or.inl ⟨value, returned, checked⟩
  | Err error =>
    apply spec_mono (value_metadata_error state inside ordinary raw vib error header present returned)
    intro output checked
    exact Or.inr ⟨error, returned, checked⟩

def OrdinaryStepResult (state : DataRecords) (raw : RawDataRecordHeader)
    (vib : ValueInformationBlock) (size : Usize) (output : Option Item × DataRecords) : Prop :=
  (∃ value dif, convert vib = ok (.Ok value) ∧
    ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif) ∧
    (ProductionWholeFieldRecord.FieldStep state raw vib value dif size output ∨
      ((state.data.drop state.offset).val.length < size.val ∧
        StepResult state (.Err .InsufficientData) (state.data.drop state.offset).len output))) ∨
  (∃ error, (convert vib = ok (.Err error) ∨
      ∃ value, convert vib = ok (.Ok value) ∧
        ProductionDifMetadata.convert raw.data_information_block = ok (.Err error)) ∧
    StepResult state (.Err (.DataInformationError error)) (state.data.drop state.offset).len output)

theorem ordinary_step_from_metadata
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (sized : raw.get_size = ok size)
    (label : ∀ value dif datum text,
      convert vib = ok (.Ok value) →
      ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif) →
      ProductionFields.outcome (ProductionProcessedHeader.adjusted vib dif).data_field_coding
        ((state.data.drop state.offset).drop size) state.msb_first (.Ok datum) →
      datum.value = some (.Text text) →
      ∃ inverse, value.has_label .InverseCompactProfile = ok inverse) :
    next state ⦃ OrdinaryStepResult state raw vib size ⦄ := by
  have extensionBound :=
    (ProductionHeaderExtension.raw_extension_bounds (state.data.drop state.offset) raw header).2 vib present
  obtain ⟨result, returned⟩ :=
    ProductionVifHead.metadata_with_head firstByte copied splitFirst optionTry branch vib (by
      intro extension found
      simpa [found, ProductionRawHeader.extSize] using extensionBound)
  cases result with
  | Err error =>
    apply spec_mono (value_metadata_error state inside ordinary raw vib error header present returned)
    intro output checked
    exact Or.inr ⟨error, Or.inl returned, checked⟩
  | Ok value =>
    have decoded := ProductionDifMetadata.decoded split empty raw.data_information_block
    cases actual : ProductionDifMetadata.convert raw.data_information_block with
    | div => simp [actual] at decoded
    | vis _ _ => simp [actual] at decoded
    | ret result =>
      cases result with
      | Err error =>
        apply spec_mono (dif_metadata_error state inside ordinary raw vib value error header present returned actual)
        intro output checked
        exact Or.inr ⟨error, Or.inr ⟨value, returned, actual⟩, checked⟩
      | Ok dif =>
        by_cases fits : size.val ≤ (state.data.drop state.offset).val.length
        · apply spec_mono (ProductionWholeFieldRecord.iterator_returns_with_field state inside ordinary
            raw vib value dif size header present returned actual sized fits
            (fun datum text => label value dif datum text returned actual))
          intro output checked
          exact Or.inl ⟨value, dif, returned, actual, Or.inl checked⟩
        · let metadata : ProcessedDataRecordHeader :=
            ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
          have parsed : ProductionProcessedHeader.process raw = ok (.Ok metadata) := by
            rw [ProductionProcessedHeader.with_value raw vib present value returned, actual, bind_ok]
          have oversized := Nat.lt_of_not_ge fits
          have failed := ProductionConsumption.truncated_header (state.data.drop state.offset)
            state.msb_first 0#usize raw metadata size header parsed sized oversized
          apply spec_mono (error_recovery state inside ordinary _ _ failed)
          intro output checked
          exact Or.inl ⟨value, dif, returned, actual, Or.inr ⟨oversized, checked⟩⟩

theorem ordinary_step_returns
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (sized : raw.get_size = ok size) :
    next state ⦃ OrdinaryStepResult state raw vib size ⦄ := by
  apply ordinary_step_from_metadata split empty firstByte copied splitFirst optionTry branch
    state inside ordinary raw vib size header present sized
  intro value dif datum text decodedValue decodedDif field isText
  exact ProductionRecordLabels.has_label_returns splitFirst splitLabel optionLabel value
    .InverseCompactProfile

theorem read_first_ordinary
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (len : ProductionRawHeader.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (block : UserDataBlock) (state : DataRecords)
    (selected : selection block = ok (some state)) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib) :
    readFirst block ⦃ result => ∃ entry size, result = some entry ∧
      size.val = ProductionRawHeader.rawSize raw ∧ OrdinaryStepResult state raw vib size entry ⦄ := by
  obtain ⟨dife, vife⟩ := ProductionHeaderExtension.raw_extension_bounds _ raw header
  have bound := ProductionRawHeader.decoded_bound raw dife vife
  have machineBound : 278 ≤ Usize.max := by scalar_tac
  have sized := ProductionRawHeader.raw_exact len firstByte raw (bound.trans machineBound)
  cases returned : raw.get_size with
  | div => simp [returned] at sized
  | vis _ _ => simp [returned] at sized
  | ret size =>
    rw [returned, spec_ok] at sized
    apply spec_mono (read_first block state selected _
      (ordinary_step_returns split empty firstByte copied splitFirst optionTry branch
        splitLabel optionLabel state inside ordinary raw vib size header present returned))
    rintro result ⟨entry, exactEntry, exactStep⟩
    exact ⟨entry, size, exactEntry, sized.1, exactStep⟩

#print axioms read_first_ordinary

#print axioms ordinary_step_returns

#print axioms ordinary_step_from_metadata

private theorem missing_primary_row (first second : Option U8) :
    ∃ feature, head_vif_info ⟨111#u8⟩ first second = ok (.Err (.Unimplemented feature)) := by
  have bitMask : (111#u8 &&& 127#u8) = 111#u8 := rfl
  simp only [head_vif_info, coding_exact, bind_ok, codingOf]
  simp [proof_primary_vif, lift, bitMask, proof_primary_parameters]
  repeat' split <;> simp_all [UScalar.eq_equiv, UScalar.val]

theorem unsupported_primary_metadata (firstByte : SliceFirstLaw) (copied : CopiedLaw)
    (block : ValueInformationBlock) (wire : block.value_information.data = 111#u8) :
    ∃ feature, convert block = ok (.Err (.Unimplemented feature)) := by
  rcases block with ⟨⟨byte⟩, extensions, plaintext⟩
  change byte = 111#u8 at wire
  subst byte
  let bytes := (extensions.getD (Array.to_slice (Std.Array.empty U8))).val
  have prefixResult : proof_vif_prefix extensions = ok (bytes.head?, bytes[1]?) :=
    prefix_exact firstByte copied extensions
  obtain ⟨feature, head⟩ := missing_primary_row bytes.head? bytes[1]?
  have clone : core.option.Option.Insts.CoreCloneClone.clone
      ValueInformationFieldExtensions.Insts.CoreCloneClone extensions = ok extensions := by
    cases extensions <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
      ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
  refine ⟨feature, ?_⟩
  simp [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
    coding_exact, codingOf, clone, prefixResult, proof_missing_first,
    ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone, lift,
    head, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem unsupported_primary_next (firstByte : SliceFirstLaw) (copied : CopiedLaw)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib) (wire : vib.value_information.data = 111#u8) :
    next state ⦃ result =>
      ∃ feature, StepResult state (.Err (.DataInformationError (.Unimplemented feature)))
        (state.data.drop state.offset).len result ⦄ := by
  obtain ⟨feature, rejected⟩ := unsupported_primary_metadata firstByte copied vib wire
  apply spec_mono (value_metadata_error state inside ordinary raw vib (.Unimplemented feature) header present rejected)
  intro result exact
  exact ⟨feature, exact⟩

private theorem unsupported_wire_header (firstByte : SliceFirstLaw) (splitFirst : SplitFirstLaw)
    (data : Slice U8) (rest : List U8) (wire : data.val = 1#u8 :: 111#u8 :: rest) :
    ProductionConsumption.rawHeader data =
      ok (.Ok ⟨⟨⟨1#u8⟩, none⟩, some ⟨⟨111#u8⟩, none, none⟩⟩) := by
  have enough : 1 ≤ data.val.length := by simp [wire]
  have tail : (data.drop 1#usize).val = 111#u8 :: rest := by simp [wire]
  have split : m_bus_application_layer.core.slice.Slice.split_first data =
      ok (some (1#u8, data.drop 1#usize)) := by simp [splitFirst data, wire]
  simp [ProductionConsumption.rawHeader,
    RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
    DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    DataInformationField.Insts.CoreConvertFromU8.from, DataInformationField.has_extension, split,
    DataInformationBlock.get_size, core.option.Option.as_ref, DataInformationField.is_special_function, lift,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, enough,
    ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    firstByte (data.drop 1#usize), tail, core.option.Option.ok_or,
    ValueInformationField.Insts.CoreConvertFromU8.from, ValueInformationField.has_extension,
    ValueInformationField.value_information_contains_ascii, core.result.Result.Insts.CoreOpsTry.branch]

theorem unsupported_primary_wire_next (firstByte : SliceFirstLaw) (copied : CopiedLaw)
    (splitFirst : SplitFirstLaw) (state : DataRecords)
    (rest : List U8) (wire : (state.data.drop state.offset).val = 1#u8 :: 111#u8 :: rest) :
    next state ⦃ result =>
      ∃ feature, StepResult state (.Err (.DataInformationError (.Unimplemented feature)))
        (state.data.drop state.offset).len result ⦄ := by
  have listWire : state.data.val.drop state.offset.val = 1#u8 :: 111#u8 :: rest := by simpa using wire
  have remaining := congrArg List.length listWire
  simp only [List.length_drop, List.length_cons] at remaining
  have inside : state.offset.val < state.data.val.length := by omega
  have head : state.data.val[state.offset.val]? = some 1#u8 := by
    rw [← Nat.add_zero state.offset.val, ← List.getElem?_drop, listWire]
    rfl
  have first : state.data.val[state.offset.val] = 1#u8 :=
    Option.some.inj ((getElem?_pos state.data.val state.offset.val inside).symm.trans head)
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by
    rw [first]
    decide
  exact unsupported_primary_next firstByte copied state inside ordinary
    ⟨⟨⟨1#u8⟩, none⟩, some ⟨⟨111#u8⟩, none, none⟩⟩ ⟨⟨111#u8⟩, none, none⟩
    (unsupported_wire_header firstByte splitFirst _ rest wire) rfl rfl

#print axioms unsupported_primary_wire_next
theorem read_first_unsupported_primary (firstByte : SliceFirstLaw) (copied : CopiedLaw)
    (splitFirst : SplitFirstLaw) (block : UserDataBlock) (state : DataRecords)
    (selected : selection block = ok (some state))
    (rest : List U8) (wire : (state.data.drop state.offset).val = 1#u8 :: 111#u8 :: rest) :
    readFirst block ⦃ result =>
      ∃ entry, result = some entry ∧
        ∃ feature, StepResult state (.Err (.DataInformationError (.Unimplemented feature)))
          (state.data.drop state.offset).len entry ⦄ :=
  read_first block state selected _
    (unsupported_primary_wire_next firstByte copied splitFirst state rest wire)

#print axioms read_first_unsupported_primary
#print axioms unsupported_primary_next
#print axioms wire_metadata_returns
#print axioms numeric_step_from_metadata

end ProductionRecordVif
