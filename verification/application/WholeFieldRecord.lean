import ProductionFieldsProof
import ProductionRecordFieldResultProof
import ProductionMetadataIteratorProof
import AssemblyOnRecordMetadata
import ProductionFieldConsumptionProof
import RecordRelabelProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionWholeFieldRecord

theorem field_correct (coding : DataFieldCoding) (input : Slice U8) (order : Bool) :
    coding.parse_with_order input order ⦃ ProductionFields.outcome coding input order ⦄ := by
  let tpl : LongTplHeader :=
    ⟨⟨0#u32⟩, .Err .InsufficientData, 0#u8, .Other, ⟨0#u8, 0#u8, 0#u8, ⟨0#u16⟩⟩, order⟩
  have valid := ProductionFields.parse_correct coding input (some tpl)
  rw [ProductionBcd.public_order] at valid
  exact valid

theorem field_returns (coding : DataFieldCoding) (input : Slice U8) (order : Bool) :
    ∃ field, coding.parse_with_order input order = ok field ∧
      ProductionFields.outcome coding input order field := by
  have checked := field_correct coding input order
  cases result : coding.parse_with_order input order with
  | div => simp [result] at checked
  | vis _ _ => simp [result] at checked
  | ret field =>
    rw [result] at checked
    exact ⟨field, rfl, (spec_ok _).mp checked⟩

def TextLabelReturns (metadata : ProcessedDataRecordHeader) (field : Data) : Prop :=
  ∀ text value, field.value = some (.Text text) →
    metadata.value_information = some value →
      ∃ label, value.has_label .InverseCompactProfile = ok label

private theorem relabel_returns (metadata : ProcessedDataRecordHeader) (order : Bool)
    (field : Data) (label : TextLabelReturns metadata field) :
    DataRecord.proof_relabel_data field metadata order ⦃ result => result.size = field.size ⦄ := by
  rcases field with ⟨value, size⟩
  cases value with
  | none => simp [DataRecord.proof_relabel_data, spec_ok]
  | some value =>
    cases value
    case Text text =>
      cases hasMetadata : metadata.value_information with
      | none =>
        rw [ProductionRecordRelabel.text_without_metadata text size metadata order hasMetadata]
        exact (spec_ok _).mpr rfl
      | some information =>
        obtain ⟨isInverse, classified⟩ := label text information rfl hasMetadata
        rw [ProductionRecordRelabel.text_with_metadata text size metadata order information hasMetadata isInverse classified]
        exact (spec_ok _).mpr rfl
    all_goals simp [DataRecord.proof_relabel_data, spec_ok]

theorem field_result_returns (input : Slice U8) (order : Bool) (raw : RawDataRecordHeader)
    (metadata : ProcessedDataRecordHeader) (coding : DataFieldCoding) (size : Usize)
    (bounded : size.val ≤ input.val.length)
    (field : core.result.Result Data DataRecordError)
    (checked : ProductionFields.outcome coding (input.drop size) order field)
    (label : ∀ datum, field = .Ok datum → TextLabelReturns metadata datum) :
    fieldResult input order raw metadata coding size field ⦃ _ => True ⦄ := by
  cases field with
  | Err error =>
    unfold fieldResult
    apply spec_bind (TrustedProductionFieldSize.size_correct coding (input.drop size))
    intro width _
    exact (spec_ok _).mpr trivial
  | Ok datum =>
    obtain ⟨_, fits⟩ := ProductionFields.accepted_extent coding (input.drop size) order datum checked
    unfold fieldResult
    apply spec_bind (relabel_returns metadata order datum (label datum rfl))
    intro relabelled unchanged
    have sumFits : size.val + relabelled.size.val ≤ input.val.length := by
      have dropped : (input.drop size).val.length = input.val.length - size.val := by simp
      rw [dropped] at fits
      rw [unchanged]
      omega
    simp only [Data.get_size, bind_ok]
    apply spec_bind (Usize.add_spec (sumFits.trans input.property))
    intro count exactCount
    have prefixFits : count.val ≤ input.val.length := by omega
    change (do
      let bytes ← core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨count⟩ input
      let recordBytes := bytes.getD input
      ok (core.result.Result.Ok (⟨⟨raw, metadata⟩, relabelled, recordBytes⟩ : DataRecord), recordBytes.len)) ⦃ _ => True ⦄
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.get
    rw [ite_eq_left prefixFits, bind_ok]
    exact (spec_ok _).mpr trivial

theorem iterator_with_field (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (dif : DataInformation) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedValue : ProductionProcessedHeader.values vib = ok (.Ok value))
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok size) (bounded : size.val ≤ (state.data.drop state.offset).val.length) :
    ∃ field, ProductionFields.outcome (ProductionProcessedHeader.adjusted vib dif).data_field_coding
      ((state.data.drop state.offset).drop size) state.msb_first field ∧
      ∀ item count, fieldResult (state.data.drop state.offset) state.msb_first raw
        ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
        (ProductionProcessedHeader.adjusted vib dif).data_field_coding size field = ok (item, count) →
        ProductionRecordIterator.next state ⦃ ProductionMetadataIterator.StepResult state item count ⦄ := by
  obtain ⟨field, returned, exactField⟩ := field_returns
    (ProductionProcessedHeader.adjusted vib dif).data_field_coding
    ((state.data.drop state.offset).drop size) state.msb_first
  refine ⟨field, exactField, ?_⟩
  intro item count result
  have parsed := parse_with_field (state.data.drop state.offset) state.msb_first 0#usize size raw
    vib value dif header present decodedValue decodedDif sized bounded field returned
  rw [result] at parsed
  exact ProductionRecordIterator.ordinary_forwards state inside ordinary item count parsed

noncomputable def FieldStep (state : DataRecords) (raw : RawDataRecordHeader)
    (vib : ValueInformationBlock) (value : ValueInformation) (dif : DataInformation) (size : Usize)
    (result : Option ProductionRecordIterator.Item × DataRecords) : Prop :=
  let input := state.data.drop state.offset
  let coding := (ProductionProcessedHeader.adjusted vib dif).data_field_coding
  let metadata : ProcessedDataRecordHeader := ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
  ∃ field item count,
    ProductionFields.outcome coding (input.drop size) state.msb_first field ∧
    fieldResult input state.msb_first raw metadata coding size field = ok (item, count) ∧
    ProductionMetadataIterator.StepResult state item count result

theorem iterator_returns_with_field (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (dif : DataInformation) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedValue : ProductionProcessedHeader.values vib = ok (.Ok value))
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok size) (bounded : size.val ≤ (state.data.drop state.offset).val.length)
    (label : ∀ datum text,
      ProductionFields.outcome (ProductionProcessedHeader.adjusted vib dif).data_field_coding
        ((state.data.drop state.offset).drop size) state.msb_first (.Ok datum) →
      datum.value = some (.Text text) →
        ∃ inverse, value.has_label .InverseCompactProfile = ok inverse) :
    ProductionRecordIterator.next state ⦃ FieldStep state raw vib value dif size ⦄ := by
  unfold FieldStep
  dsimp only
  obtain ⟨field, checked, forwarded⟩ := iterator_with_field state inside ordinary raw vib value dif size
    header present decodedValue decodedDif sized bounded
  let input := state.data.drop state.offset
  let coding := (ProductionProcessedHeader.adjusted vib dif).data_field_coding
  let metadata : ProcessedDataRecordHeader := ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
  have finished := field_result_returns input state.msb_first raw metadata coding size bounded field checked (by
    intro datum accepted text classified isText presentValue
    change some value = some classified at presentValue
    have same := Option.some.inj presentValue
    subst classified
    exact label datum text (accepted ▸ checked) isText)
  change fieldResult input state.msb_first raw metadata coding size field ⦃ _ => True ⦄ at finished
  cases result : fieldResult input state.msb_first raw metadata coding size field with
  | div => simp [result] at finished
  | vis _ _ => simp [result] at finished
  | ret pair =>
    obtain ⟨item, count⟩ := pair
    apply spec_mono (forwarded item count result)
    intro out agreement
    exact ⟨field, item, count, checked, result, agreement⟩

theorem fixed_numeric_not_text (coding : DataFieldCoding) (input : Slice U8) (order : Bool)
    (datum : Data) (text : TextUnit)
    (fixed : (ProductionIntegerPublic.fixedWidth coding).isSome = true ∨
      (ProductionBcd.fixedDigits coding).isSome = true)
    (decoded : ProductionFields.outcome coding input order (.Ok datum)) :
    datum.value ≠ some (.Text text) := by
  intro isText
  cases width : ProductionIntegerPublic.fixedWidth coding with
  | some n =>
    simp only [ProductionFields.outcome, width, ProductionIntegerPublic.agrees] at decoded
    split at decoded
    · rw [isText] at decoded
      have impossible := Option.some.inj decoded.2
      unfold ProductionNarrowInteger.integerValue at impossible
      split at impossible
      · contradiction
      · split at impossible <;> contradiction
    · contradiction
  | none =>
    cases digits : ProductionBcd.fixedDigits coding with
    | none => simp [width, digits] at fixed
    | some n =>
      simp only [ProductionFields.outcome, width, digits, ProductionBcd.fastAgrees] at decoded
      split at decoded
      · obtain ⟨_, _, _, _, _, _, number⟩ := decoded
        rw [isText] at number
        exact DataType.noConfusion (Option.some.inj number)
      · contradiction

theorem fixed_numeric_step (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (dif : DataInformation) (size : Usize)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedValue : ProductionProcessedHeader.values vib = ok (.Ok value))
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok size) (bounded : size.val ≤ (state.data.drop state.offset).val.length)
    (fixed :
      (ProductionIntegerPublic.fixedWidth (ProductionProcessedHeader.adjusted vib dif).data_field_coding).isSome = true ∨
      (ProductionBcd.fixedDigits (ProductionProcessedHeader.adjusted vib dif).data_field_coding).isSome = true) :
    ProductionRecordIterator.next state ⦃ FieldStep state raw vib value dif size ⦄ := by
  apply iterator_returns_with_field state inside ordinary raw vib value dif size
    header present decodedValue decodedDif sized bounded
  intro datum text decoded isText
  exact (fixed_numeric_not_text _ _ _ datum text fixed decoded isText).elim

#print axioms field_correct
#print axioms iterator_returns_with_field

end ProductionWholeFieldRecord
