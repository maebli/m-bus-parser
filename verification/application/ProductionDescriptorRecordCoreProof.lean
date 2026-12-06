import RecordCompleteRunOnWired
import FieldsCoreOnWired
import ProductionInverseLabelProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer data_record data_information variable_user_data value_information
open ProductionRecordIterator ProductionMetadataIterator ProductionRecordCompleteRun ProductionWiredFieldExtent

namespace ProductionDescriptorRecord

theorem parse_success (input : Slice U8) (order : Bool) (raw : RawDataRecordHeader)
    (header : ProcessedDataRecordHeader) (size : Usize) (field decoded : Data)
    (rawHeader : ProductionConsumption.rawHeader input = ok (.Ok raw))
    (processed : ProductionConsumption.processedHeader raw = ok (.Ok header))
    (sized : raw.get_size = ok size)
    (returned : (coding header).parse_with_order (input.drop size) order = ok (.Ok field))
    (relabelled : DataRecord.proof_relabel_data field header order = ok decoded)
    (fits : size.val + decoded.size.val ≤ input.val.length) :
    let bytes := Slice.from (input.val.take (size.val + decoded.size.val))
      (by rw [List.length_take]; exact (min_le_right _ _).trans input.property)
    DataRecord.parse input order 0#usize = ok (.Ok ⟨⟨raw, header⟩, decoded, bytes⟩, bytes.len) := by
  have fitHeader : size.val ≤ input.val.length := by omega
  have getSuffix :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input ⟨size⟩ =
        ok (some (input.drop size)) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨size⟩ input = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
    rw [ite_eq_left fitHeader]
  have getCoding : core.option.Option.map_or
      DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding
      header.data_information (.SpecialFunctions .ManufacturerSpecific) () = ok (coding header) := by
    cases header with
    | mk info value => cases info <;> rfl
  have asRef : core.option.Option.as_ref header.data_information = ok header.data_information := by
    cases header.data_information <;> rfl
  have capacity : size.val + decoded.size.val ≤ Usize.max := fits.trans input.property
  let total : Usize := Usize.ofNatCore (size.val + decoded.size.val) (by scalar_tac)
  have add : size + decoded.size = ok total := by
    have stepped := Usize.add_spec (x := size) (y := decoded.size) (by scalar_tac)
    obtain ⟨sum, r, value⟩ := ProductionIteratorClosure.result_exists stepped
    have same : sum = total := UScalar.eq_of_val_eq value
    simpa [same] using r
  unfold ProductionConsumption.rawHeader at rawHeader
  unfold ProductionConsumption.processedHeader at processed
  unfold DataRecord.parse
  simp only [rawHeader, processed, sized, getSuffix, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, asRef, getCoding, returned, relabelled, Data.get_size,
    add]
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, total, fits, lift, core.option.Option.unwrap_or, RecordAssembly.assemble_correct, List.slice]

theorem at_offset (extentAll : ∀ kind, CodingExtent kind) (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize) (field : Data)
    (rawHeader : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (processed : ProductionConsumption.processedHeader raw = ok (.Ok header))
    (sized : raw.get_size = ok size) (fitHeader : size.val ≤ state.data.val.length - state.offset.val)
    (returned : (coding header).parse_with_order ((state.data.drop state.offset).drop size)
      state.msb_first = ok (.Ok field)) :
    next state ⦃ result =>
      ∃ decoded bytes, DataRecord.proof_relabel_data field header state.msb_first = ok decoded ∧
        decoded.size = field.size ∧
        bytes.val = (state.data.val.drop state.offset.val).take (size.val + field.size.val) ∧
        bytes.val.length = size.val + field.size.val ∧
        StepResult state (.Ok ⟨⟨raw, header⟩, decoded, bytes⟩) bytes.len result ⦄ := by
  let input := state.data.drop state.offset
  let body := input.drop size
  obtain ⟨result, ran, extent⟩ := ProductionIteratorClosure.result_exists
    (extentAll (coding header) body state.msb_first)
  change (coding header).parse_with_order body state.msb_first = _ at returned
  rw [returned] at ran
  obtain rfl := Result.ok_injective ran
  change field.size.val ≤ body.val.length at extent
  have fits : size.val + field.size.val ≤ input.val.length := by
    simp only [body, Slice.drop, Slice.from_val, List.length_drop] at extent
    have h : size.val ≤ input.val.length := by simpa [input, Slice.drop] using fitHeader
    omega
  obtain ⟨decoded, relabel, sameSize⟩ := relabel_preserves_size field header state.msb_first
  have fit : size.val + decoded.size.val ≤ input.val.length := by simpa [sameSize] using fits
  have parsed := parse_success input state.msb_first raw header size field decoded
    rawHeader processed sized returned relabel fit
  apply spec_mono (ordinary_forwards state inside ordinary _ _ parsed)
  intro result step
  refine ⟨decoded, _, relabel, sameSize, ?_, ?_, step⟩
  · simp [input, Slice.drop, sameSize]
  · simp [List.length_take, sameSize, Nat.min_eq_left fits]

def ValueOutcome (header : ProcessedDataRecordHeader) (order : Bool) (field decoded : Data) : Prop :=
  match field.value, header.value_information with
  | some (.Text text), some metadata =>
    let inverse := metadata.head_labels.val.any ProductionInverseLabel.isInverse ||
      ProductionInverseLabel.scan false metadata.orthogonal.val
    decoded = ⟨some (if inverse then .InverseCompactProfile ⟨text.bytes, order⟩ else .Text text), field.size⟩
  | _, _ => decoded = field

theorem relabel_exact (header : ProcessedDataRecordHeader) (order : Bool) (field decoded : Data)
    (returned : DataRecord.proof_relabel_data field header order = ok decoded) :
    ValueOutcome header order field decoded := by
  by_cases hasText : ∃ text, field.value = some (.Text text)
  · obtain ⟨text, present⟩ := hasText
    obtain ⟨value, size⟩ := field
    change value = some (.Text text) at present
    subst value
    cases metadata : header.value_information with
    | none =>
      have exactField := ProductionRecordRelabel.text_without_metadata text size header order metadata
      simpa [ValueOutcome, metadata] using Result.ok_injective (returned.symm.trans exactField)
    | some info =>
      have exactField := ProductionRecordRelabel.text_with_metadata text size header order info metadata _
        (ProductionInverseLabel.has_label_exact info)
      simpa [ValueOutcome, metadata] using Result.ok_injective (returned.symm.trans exactField)
  · have exactField := ProductionRecordRelabel.nontext field header order (fun text present => hasText ⟨text, present⟩)
    have same := Result.ok_injective (returned.symm.trans exactField)
    unfold ValueOutcome
    split
    · exact False.elim (hasText ⟨_, by assumption⟩)
    · exact same

theorem value_at_offset (extentAll : ∀ kind, CodingExtent kind) (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize) (field : Data)
    (rawHeader : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (processed : ProductionConsumption.processedHeader raw = ok (.Ok header))
    (sized : raw.get_size = ok size) (fitHeader : size.val ≤ state.data.val.length - state.offset.val)
    (returned : (coding header).parse_with_order ((state.data.drop state.offset).drop size)
      state.msb_first = ok (.Ok field)) :
    next state ⦃ result =>
      ProductionFields.outcome (coding header) ((state.data.drop state.offset).drop size) state.msb_first (.Ok field) ∧
      ∃ decoded bytes, ValueOutcome header state.msb_first field decoded ∧
        decoded.size = field.size ∧
        bytes.val = (state.data.val.drop state.offset.val).take (size.val + field.size.val) ∧
        bytes.val.length = size.val + field.size.val ∧
        StepResult state (.Ok ⟨⟨raw, header⟩, decoded, bytes⟩) bytes.len result ⦄ := by
  have verified := ProductionFields.ordered (coding header) ((state.data.drop state.offset).drop size) state.msb_first
  rw [returned, spec_ok] at verified
  apply spec_mono (at_offset extentAll state inside ordinary raw header size field rawHeader processed sized fitHeader returned)
  rintro result ⟨decoded, bytes, relabelled, equalSize, rawBytes, exactSize, step⟩
  exact ⟨verified, decoded, bytes, relabel_exact header state.msb_first field decoded relabelled,
    equalSize, rawBytes, exactSize, step⟩

theorem coding_of_metadata (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader)
    (vib : ValueInformationBlock) (dif : DataInformation) (value : ValueInformation)
    (present : raw.value_information_block = some vib)
    (information : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (metadata : ProductionProcessedHeader.values vib = ok (.Ok value))
    (processed : ProductionConsumption.processedHeader raw = ok (.Ok header)) :
    coding header = ProductVifProof.calendarCoding vib.value_information.data.val dif.data_field_coding := by
  have exactHeader := ProductionProcessedHeader.with_value raw vib present value metadata
  rw [information, bind_ok] at exactHeader
  change ProductionProcessedHeader.process raw = _ at processed
  have equal := Result.ok_injective (processed.symm.trans exactHeader)
  cases equal
  rfl

def RecordValues (input : Slice U8) (order : Bool) : Prop :=
  ∀ (offset : Usize) (inside : offset.val < input.val.length),
    input.val[offset.val].val % 16 ≠ 15 →
    ∀ (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize),
      ProductionConsumption.rawHeader (input.drop offset) = ok (.Ok raw) →
      ProductionConsumption.processedHeader raw = ok (.Ok header) →
      raw.get_size = ok size → size.val ≤ input.val.length - offset.val →
      let body := (input.drop offset).drop size
      ∃ fieldResult, (coding header).parse_with_order body order = ok fieldResult ∧
        ProductionFields.outcome (coding header) body order fieldResult ∧
        ∀ field, fieldResult = .Ok field →
          let state : DataRecords := ⟨offset, input, order⟩
          next state ⦃ result =>
            ∃ decoded bytes, ValueOutcome header order field decoded ∧
              decoded.size = field.size ∧
              bytes.val = (input.val.drop offset.val).take (size.val + field.size.val) ∧
              bytes.val.length = size.val + field.size.val ∧
              StepResult state (.Ok ⟨⟨raw, header⟩, decoded, bytes⟩) bytes.len result ⦄

theorem every_offset (extentAll : ∀ kind, CodingExtent kind) (input : Slice U8) (order : Bool) : RecordValues input order := by
  intro offset inside ordinary raw header size rawHeader processed sized fitHeader
  let body := (input.drop offset).drop size
  obtain ⟨fieldResult, returned, verified⟩ := ProductionIteratorClosure.result_exists
    (ProductionFields.ordered (coding header) body order)
  refine ⟨fieldResult, returned, verified, ?_⟩
  intro field successful
  rw [successful] at returned
  exact spec_mono
    (value_at_offset extentAll ⟨offset, input, order⟩ inside ordinary raw header size field
      rawHeader processed sized fitHeader returned) (fun _ step => step.2)

end ProductionDescriptorRecord
