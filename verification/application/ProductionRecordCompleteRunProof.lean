import ProductionWiredFieldExtent
import RecordIteratorRunOnRoot
import RecordIteratorClosureOnRoot
import ProductionRecordHeaderTotalProof
import RecordAssemblyOnRoot
import TrustedSizeOnRootRecords
import RecordLabelsOnRootRecords
import RelabelOnRootRecords

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer m_bus_application_layer.data_record m_bus_application_layer.data_information
open ProductionRecordIterator ProductionIteratorRun ProductionWiredFieldExtent

namespace ProductionRecordCompleteRun

def OrdinaryReturns : Prop :=
  ∀ (state : DataRecords) (inside : state.offset.val < state.data.val.length),
    state.data.val[state.offset.val].val % 16 ≠ 15 →
      ∃ item count, DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize = ok (item, count)

def AcceptedHeaderReturns : Prop :=
  ∀ (data : Slice U8) (order : Bool) (raw : RawDataRecordHeader)
    (header : ProcessedDataRecordHeader) (size : Usize),
    ProductionConsumption.rawHeader data = ok (.Ok raw) →
    ProductionConsumption.processedHeader raw = ok (.Ok header) →
    raw.get_size = ok size → size.val ≤ data.val.length →
    ∃ item count, DataRecord.parse data order 0#usize = ok (item, count)

def coding (header : ProcessedDataRecordHeader) : DataFieldCoding :=
  header.data_information.elim (.SpecialFunctions .ManufacturerSpecific) (·.data_field_coding)

def FieldStagesReturn : Prop :=
  ∀ (data : Slice U8) (order : Bool) (raw : RawDataRecordHeader)
    (header : ProcessedDataRecordHeader) (size : Usize),
    ProductionConsumption.rawHeader data = ok (.Ok raw) →
    ProductionConsumption.processedHeader raw = ok (.Ok header) →
    raw.get_size = ok size → size.val ≤ data.val.length →
    ∃ decoded, (coding header).parse_with_order (data.drop size) order = ok decoded ∧
      match decoded with
      | .Err _ => True
      | .Ok field => size.val + field.size.val ≤ Usize.max

theorem field_stages_of_extent (extent : ∀ kind, CodingExtent kind) : FieldStagesReturn := by
  intro data order raw header size _ _ _ fits
  obtain ⟨decoded, returned, bounded⟩ :=
    ProductionIteratorClosure.result_exists (extent (coding header) (data.drop size) order)
  refine ⟨decoded, returned, ?_⟩
  cases decoded with
  | Err _ => trivial
  | Ok field =>
    change field.size.val ≤ (data.drop size).val.length at bounded
    have cap := data.property
    simp only [Slice.drop, Slice.from_val, List.length_drop] at bounded
    omega

theorem relabel_preserves_size (field : Data) (header : ProcessedDataRecordHeader) (order : Bool) :
    ∃ relabelled, DataRecord.proof_relabel_data field header order = ok relabelled ∧
      relabelled.size = field.size := by
  by_cases hasText : ∃ text, field.value = some (.Text text)
  · obtain ⟨text, present⟩ := hasText
    obtain ⟨value, size⟩ := field
    change value = some (.Text text) at present
    subst value
    cases metadata : header.value_information with
    | none => exact ⟨_, ProductionRecordRelabel.text_without_metadata text size header order metadata, rfl⟩
    | some info =>
      have options : ProductionRecordLabels.OptionLabelLaw := by
        constructor
        · intro item
          cases item <;> rfl
        · exact TrustedProductionFieldSize.option_residual_correct _ none
      obtain ⟨inverse, label⟩ := ProductionRecordLabels.has_label_returns ProductionHeaderStd.split_exact
        ProductionHeaderStd.split_exact options info .InverseCompactProfile
      exact ⟨_, ProductionRecordRelabel.text_with_metadata text size header order info metadata inverse label, rfl⟩
  · exact ⟨field, ProductionRecordRelabel.nontext field header order (fun text present => hasText ⟨text, present⟩), rfl⟩

theorem accepted_header_of_fields (fields : FieldStagesReturn) : AcceptedHeaderReturns := by
  intro input order raw header size decodedHeader processed sized fit
  obtain ⟨decoded, fieldDecoded, stages⟩ := fields input order raw header size decodedHeader processed sized fit
  have getSuffix :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input ⟨size⟩ =
        ok (some (input.drop size)) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨size⟩ input = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
    rw [ite_eq_left fit]
  unfold DataRecord.parse
  unfold ProductionConsumption.rawHeader at decodedHeader
  unfold ProductionConsumption.processedHeader at processed
  simp only [decodedHeader, processed, sized, getSuffix, bind_ok]
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have getCoding : core.option.Option.map_or
      DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding
      header.data_information (.SpecialFunctions .ManufacturerSpecific) () = ok (coding header) := by
    cases header with
    | mk info value => cases info <;> rfl
  have asRef : core.option.Option.as_ref header.data_information = ok header.data_information := by
    cases header.data_information <;> rfl
  simp only [asRef, bind_ok, getCoding, fieldDecoded]
  cases decoded with
  | Err error =>
    obtain ⟨count, counted, _⟩ := ProductionIteratorClosure.result_exists
      (TrustedProductionFieldSize.size_correct (coding header) (input.drop size))
    simp only [counted, bind_ok]
    cases count with
    | none =>
      simp [core.option.Option.and_then, core.option.Option.filter]
    | some count =>
      simp only [core.option.Option.and_then,
        DataRecord.parse.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once, bind_ok]
      cases combined : count.checked_add size with
      | none => simp [core.option.Option.filter]
      | some total =>
        simp only [core.option.Option.filter,
          DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once]
        split <;> simp [bind_ok]
        by_cases within : total.val ≤ input.val.length <;> simp [within]
  | Ok field =>
    obtain ⟨relabelled, relabel, equalSize⟩ := relabel_preserves_size field header order
    have fits : size.val + relabelled.size.val ≤ Usize.max := by rw [equalSize]; exact stages
    have addition := Usize.add_spec (x := size) (y := relabelled.size) fits
    cases sum : size + relabelled.size with
    | div => simp [sum] at addition
    | vis _ _ => simp [sum] at addition
    | ret total =>
      simp only [relabel, bind_ok, Data.get_size, sum, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeToUsizeSlice.get]
      split <;> simp only [bind_ok, lift, core.option.Option.unwrap_or, RecordAssembly.assemble_correct] <;>
        exact ⟨_, _, rfl⟩

theorem ordinary_of_accepted_header (ascii : ProductionVifWire.AsciiLaw)
    (fields : AcceptedHeaderReturns) : OrdinaryReturns := by
  intro state _ _
  let input := state.data.drop state.offset
  obtain ⟨decoded, parsed⟩ := ProductionRawHeaderTotal.raw_header_returns ascii input
  cases decoded with
  | Err error =>
    exact ⟨_, _, ProductionConsumption.raw_error input state.msb_first 0#usize error parsed⟩
  | Ok raw =>
    obtain ⟨processed, decodedHeader⟩ := ProductionRecordHeaderTotal.metadata_returns input raw parsed
    cases processed with
    | Err error =>
      exact ⟨_, _, ProductionConsumption.processed_error input state.msb_first 0#usize raw error parsed decodedHeader⟩
    | Ok header =>
      obtain ⟨size, sized⟩ := ProductionHeaderExtension.raw_size_returns
        ProductionDifeLength.dife_len_exact (fun _ => rfl) input raw parsed
      by_cases fit : size.val ≤ input.val.length
      · exact fields input state.msb_first raw header size parsed decodedHeader sized fit
      · exact ⟨_, _, ProductionConsumption.truncated_header input state.msb_first 0#usize raw header size
          parsed decodedHeader sized (Nat.lt_of_not_ge fit)⟩

def CompleteRun (start : DataRecords) : Prop :=
  ∃ items final, Run start items final ∧ final.data = start.data ∧ final.msb_first = start.msb_first ∧
    final.offset.val = start.data.val.length ∧ next final = ok (none, final) ∧
    items.length ≤ start.data.val.length ∧
    (∀ other ending, Run start other ending → other = items ∧ ending = final)

theorem run_from_start (fields : FieldStagesReturn) (start : DataRecords)
    (zero : start.offset = 0#usize) : CompleteRun start := by
  have valid : start.offset.val ≤ start.data.val.length := by simp [zero]
  obtain ⟨items, final, complete⟩ := iterate (fun state inside => by
    have checked := ProductionIteratorClosure.next_closes ProductionHeaderStd.split_exact (by
      intro cursor present usual
      obtain ⟨item, size, decoded⟩ := ordinary_of_accepted_header TrustedRustStdModel.slice_ascii_exact (accepted_header_of_fields fields) cursor present usual
      apply spec_mono (ordinary_forwards cursor present usual item size decoded)
      intros
      trivial) state
    cases returned : next state with
    | div => simp [returned] at checked
    | vis _ _ => simp [returned] at checked
    | ret pair =>
      obtain ⟨item, after⟩ := pair
      rw [spec_ok]
      exact next_return_bounds state after item inside returned) start valid
  obtain ⟨bytes, order, cursor, count⟩ := run_bounds valid complete
  have terminal := ProductionIteratorClosure.exhausted final (by rw [bytes, cursor])
  exact ⟨items, final, complete, bytes, order, cursor, terminal,
    count.trans (Nat.sub_le _ _), fun _ _ other => run_unique other complete⟩

#print axioms relabel_preserves_size
#print axioms run_from_start

end ProductionRecordCompleteRun
