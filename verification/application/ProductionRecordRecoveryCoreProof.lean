import ProductionProcessedVifPredictionProof
import ProductionDescriptorRecordCoreOnWired
import RawDescriptorPredictionOnRoot

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_application_layer data_record data_information variable_user_data
open ProductionRecordIterator ProductionMetadataIterator
open ProductionRecordCompleteRun (coding)
open ProductionWiredFieldExtent

namespace ProductionRecordRecovery

def recoveredLength (available header : Nat) (declared : Option Nat) : Nat :=
  match declared with
  | none => available
  | some field =>
    let total := header + field
    if 0 < total ∧ total ≤ available then total else available

private theorem checked_length (input : Slice U8) (size : Usize) (declared : Option Usize) :
    (((declared.bind (fun field => field.checked_add size)).filter
      (fun total => total != 0#usize && total ≤ input.len)).getD input.len).val =
      recoveredLength input.val.length size.val (declared.map UScalar.val) := by
  cases declared with
  | none => rfl
  | some width =>
    have addition := Usize.checked_add_bv_spec width size
    cases returned : width.checked_add size with
    | none =>
      rw [returned] at addition
      have tooWide : ¬ size.val + width.val ≤ input.val.length := by
        have maximum := input.property
        omega
      simp [Option.bind, returned, recoveredLength, tooWide]
    | some total =>
      rw [returned] at addition
      have sum : total.val = size.val + width.val := by omega
      have nz : total ≠ 0#usize ↔ 0 < total.val := by
        constructor
        · intro nonzero
          by_contra h
          exact nonzero (UScalar.eq_of_val_eq (by change total.val = 0; omega))
        · intro positive eq
          subst total
          exact (Nat.lt_irrefl 0) positive
      simp [Option.bind, Option.filter, Option.getD, returned, nz, UScalar.le_equiv,
        recoveredLength, sum]
      by_cases valid : (0 < size.val ∨ 0 < width.val) ∧ size.val + width.val ≤ input.val.length
      · simp [valid, sum]
      · simp [valid]

theorem field_error (input : Slice U8) (order : Bool)
    (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize) (error : DataRecordError)
    (rawHeader : ProductionConsumption.rawHeader input = ok (.Ok raw))
    (processed : ProductionConsumption.processedHeader raw = ok (.Ok header))
    (sized : raw.get_size = ok size) (fits : size.val ≤ input.val.length)
    (returned : (coding header).parse_with_order (input.drop size) order = ok (.Err error)) :
    ∃ count, DataRecord.parse input order 0#usize = ok (.Err error, count) ∧
      count.val = recoveredLength input.val.length size.val
        (ProductionFieldSize.declaredSize (coding header) (input.drop size).val) := by
  obtain ⟨declared, ran, extent⟩ := ProductionIteratorClosure.result_exists
    (TrustedProductionFieldSize.size_correct (coding header) (input.drop size))
  let recover := ((declared.bind (fun (field : Usize) => field.checked_add size)).filter
    (fun total => total != 0#usize && total ≤ input.len)).getD input.len
  refine ⟨recover, ?_, (checked_length input size declared).trans (congrArg _ extent)⟩
  have suffix :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input ⟨size⟩ =
        ok (some (input.drop size)) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨size⟩ input = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
    rw [ite_eq_left fits]
  have getCoding : core.option.Option.map_or
      DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding
      header.data_information (.SpecialFunctions .ManufacturerSpecific) () = ok (coding header) := by
    cases header with
    | mk info value => cases info <;> rfl
  have asRef : core.option.Option.as_ref header.data_information = ok header.data_information := by
    cases header.data_information <;> rfl
  unfold ProductionConsumption.rawHeader at rawHeader
  unfold ProductionConsumption.processedHeader at processed
  unfold DataRecord.parse
  simp only [rawHeader, processed, sized, suffix, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, asRef, getCoding, returned, ran, recover]
  cases declared with
  | none => simp [core.option.Option.and_then, core.option.Option.filter]
  | some width =>
    simp only [core.option.Option.and_then, Option.bind,
      DataRecord.parse.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once, bind_ok]
    cases added : width.checked_add size with
    | none => simp [core.option.Option.filter]
    | some total =>
      by_cases zero : total.val = 0 <;> simp [zero, core.option.Option.filter, Option.filter, Option.getD,
        DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once];
        split <;> simp_all

inductive Failure (input : Slice U8) (order : Bool) : DataRecordError → Nat → Prop
  | raw (error : DataRecordError)
      (predicted : ProductionRawDescriptorPrediction.raw input.val = .error error) :
      Failure input order error input.val.length
  | processed (raw : RawDataRecordHeader) (error : DataRecordError)
      (decoded : ProductionConsumption.rawHeader input = ok (.Ok raw))
      (returned : ProductionConsumption.processedHeader raw = ok (.Err error)) :
      Failure input order error input.val.length
  | truncated (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize)
      (decoded : ProductionConsumption.rawHeader input = ok (.Ok raw))
      (returned : ProductionConsumption.processedHeader raw = ok (.Ok header))
      (sized : raw.get_size = ok size) (oversized : input.val.length < size.val) :
      Failure input order .InsufficientData input.val.length
  | field (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize) (error : DataRecordError)
      (decoded : ProductionConsumption.rawHeader input = ok (.Ok raw))
      (processed : ProductionConsumption.processedHeader raw = ok (.Ok header))
      (sized : raw.get_size = ok size) (fits : size.val ≤ input.val.length)
      (expected : ProductionFields.outcome (coding header) (input.drop size) order (.Err error))
      (returned : (coding header).parse_with_order (input.drop size) order = ok (.Err error)) :
      Failure input order error (recoveredLength input.val.length size.val
        (ProductionFieldSize.declaredSize (coding header) (input.drop size).val))

def Reading (state : DataRecords) (result : Option Item × DataRecords) : Prop :=
  ∃ item count, StepResult state item count result ∧
    match item with
    | .Err error => Failure (state.data.drop state.offset) state.msb_first error count.val
    | .Ok record =>
      record.raw_bytes.val = (state.data.val.drop state.offset.val).take count.val ∧
      record.raw_bytes.len = count ∧
      ProductionConsumption.rawHeader (state.data.drop state.offset) =
        ok (.Ok record.data_record_header.raw_data_record_header) ∧
      ProductionConsumption.processedHeader record.data_record_header.raw_data_record_header =
        ok (.Ok record.data_record_header.processed_data_record_header)

theorem ordinary (extentAll : ∀ kind, CodingExtent kind) (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (normal : state.data.val[state.offset.val].val % 16 ≠ 15) :
    next state ⦃ Reading state ⦄ := by
  let input := state.data.drop state.offset
  obtain ⟨rawResult, rawHeader⟩ := ProductionRawHeaderTotal.raw_header_returns TrustedRustStdModel.slice_ascii_exact input
  cases rawResult with
  | Err error =>
    apply spec_mono (ordinary_forwards state inside normal _ _ (ProductionConsumption.raw_error input _ _ error rawHeader))
    intro result step
    exact ⟨_, _, step, Failure.raw error ((ProductionRawDescriptorPrediction.error_exact input error).mpr rawHeader)⟩
  | Ok raw =>
    obtain ⟨processedResult, processed⟩ := ProductionRecordHeaderTotal.metadata_returns input raw rawHeader
    cases processedResult with
    | Err error =>
      apply spec_mono (ordinary_forwards state inside normal _ _
        (ProductionConsumption.processed_error input _ _ raw error rawHeader processed))
      intro result step
      exact ⟨_, _, step, Failure.processed raw error rawHeader processed⟩
    | Ok header =>
      obtain ⟨size, sized⟩ := ProductionHeaderExtension.raw_size_returns
        ProductionDifeLength.dife_len_exact (fun _ => rfl) input raw rawHeader
      by_cases fits : size.val ≤ input.val.length
      · obtain ⟨fieldResult, returned, verified⟩ :=
          ProductionIteratorClosure.result_exists (ProductionFields.ordered (coding header) (input.drop size) state.msb_first)
        cases fieldResult with
        | Err error =>
          obtain ⟨count, parsed, recovered⟩ := field_error input state.msb_first raw header size error
            rawHeader processed sized fits returned
          apply spec_mono (ordinary_forwards state inside normal _ _ parsed)
          intro result step
          exact ⟨_, _, step, recovered ▸ Failure.field raw header size error rawHeader processed sized fits verified returned⟩
        | Ok field =>
          have capacity : size.val ≤ state.data.val.length - state.offset.val := by
            simpa [input, Slice.drop] using fits
          apply spec_mono (ProductionDescriptorRecord.at_offset extentAll state inside normal raw header size field
            rawHeader processed sized capacity returned)
          rintro result ⟨decoded, bytes, _, _, rawBytes, exactSize, step⟩
          exact ⟨_, _, step, by simpa [exactSize] using rawBytes, rfl, rawHeader, processed⟩
      · have oversized := Nat.lt_of_not_ge fits
        apply spec_mono (ordinary_forwards state inside normal _ _
          (ProductionConsumption.truncated_header input _ _ raw header size rawHeader processed sized oversized))
        intro result step
        exact ⟨_, _, step, Failure.truncated raw header size rawHeader processed sized oversized⟩

theorem marker (state : DataRecords) (inside : state.offset.val < state.data.val.length) (byte : U8)
    (wire : state.data.val[state.offset.val] = byte) (recognized : ProductionMarkerRecord.Marker byte) :
    next state ⦃ Reading state ⦄ := by
  let input := state.data.drop state.offset
  have bytes : input.val = byte :: state.data.val.drop (state.offset.val + 1) := by
    simp only [input, Slice.drop, Slice.from_val]
    rw [List.drop_eq_getElem_cons inside, wire]
  obtain ⟨⟨item, count⟩, parsed, ⟨record, same, _, headers, rawBytes⟩⟩ :=
    ProductionIteratorClosure.result_exists (ProductionMarkerRecord.marker_exact ProductionHeaderStd.split_exact
      input byte _ bytes recognized state.msb_first)
  cases same
  apply spec_mono (marker_forwards state inside byte wire recognized _ _ parsed)
  intro result ⟨returned, data, order, cursor⟩
  have length : input.val.length = state.data.val.length - state.offset.val := by
    simp [input, Slice.drop]
  have consumed : record.raw_bytes.val.length = if byte = 127#u8 then 1 else input.val.length := by
    rw [rawBytes]
    split <;> simp
  refine ⟨_, record.raw_bytes.len, ⟨returned, data, order, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
  · change result.2.offset.val = state.offset.val + record.raw_bytes.val.length
    rw [cursor, consumed]
    split <;> omega
  · split at cursor <;> omega
  · split at cursor <;> omega
  · simp only [Slice.len_val]
    have dataInput : input.val = state.data.val.drop state.offset.val := by simp [input, Slice.drop]
    rw [← dataInput]
    change record.raw_bytes.val = input.val.take record.raw_bytes.val.length
    rw [consumed, rawBytes]
    split
    · simp [bytes]
    · simp
  · rw [headers]
    exact ProductionMarkerRecord.header ProductionHeaderStd.split_exact input byte _ bytes recognized
  · rw [headers]
    exact ProductionMarkerRecord.processed byte recognized

private theorem split_padding (bytes : List U8) :
    ∃ padding rest, bytes = padding ++ rest ∧
      (∀ byte ∈ padding, Skipped byte) ∧ (∀ byte tail, rest = byte :: tail → ¬ Skipped byte) := by
  induction bytes with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons byte tail ih =>
    by_cases skipped : Skipped byte
    · obtain ⟨padding, rest, source, valid, head⟩ := ih
      refine ⟨byte :: padding, rest, by simp [source], ?_, head⟩
      intro item member
      rcases List.mem_cons.mp member with same | old
      · exact same ▸ skipped
      · exact valid item old
    · exact ⟨[], byte :: tail, rfl, by simp, by
        intro item remaining same
        have first := (List.cons.inj same).1
        exact first ▸ skipped⟩

private theorem classify (byte : U8) (special : byte.val % 16 = 15) :
    ProductionMarkerRecord.Marker byte ∨ Skipped byte := by
  rcases byte with ⟨⟨raw⟩⟩
  change Fin 256 at raw
  fin_cases raw <;> first
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr (Or.inl rfl))
    | exact Or.inl (Or.inr (Or.inr rfl))
    | exact Or.inr ⟨rfl, Or.inl rfl⟩
    | exact Or.inr ⟨rfl, Or.inr rfl⟩
    | simp [UScalar.val] at special

def CursorOutcome (state : DataRecords) (result : Option Item × DataRecords) : Prop :=
  (state.data.val.length ≤ state.offset.val ∧ result = (none, state)) ∨
    ∃ padding rest offset,
      state.data.val.drop state.offset.val = padding ++ rest ∧
      (∀ byte ∈ padding, Skipped byte) ∧
      offset.val = state.offset.val + padding.length ∧
      match rest with
      | [] => result = (none, {state with offset := state.data.len})
      | byte :: _ => ¬ Skipped byte ∧ Reading {state with offset} result

theorem every_offset (extentAll : ∀ kind, CodingExtent kind) (state : DataRecords) : next state ⦃ CursorOutcome state ⦄ := by
  by_cases inside : state.offset.val < state.data.val.length
  · obtain ⟨padding, rest, source, skipped, reading⟩ := split_padding (state.data.val.drop state.offset.val)
    obtain ⟨offset, advanced, _, suffix, equal⟩ :=
      skip_prefix padding rest state inside.le source skipped
    cases rest with
    | nil =>
      have allSkipped : ∀ byte ∈ state.data.val.drop state.offset.val, Skipped byte := by
        simpa [source] using skipped
      rw [skip_to_end state inside.le allSkipped, spec_ok]
      exact Or.inr ⟨padding, [], offset, source, skipped, advanced, rfl⟩
    | cons byte tail =>
      let found := {state with offset := offset}
      have present : found.offset.val < found.data.val.length := by
        have len := congrArg List.length suffix
        simp only [List.length_drop, List.length_cons] at len
        change offset.val < state.data.val.length
        omega
      have first : found.data.val[found.offset.val] = byte := by
        have atHead := List.drop_eq_getElem_cons present
        change state.data.val.drop offset.val = _ at atHead
        rw [suffix] at atHead
        exact (List.cons.inj atHead).1.symm
      have significant := reading byte tail rfl
      have step : next found ⦃ Reading found ⦄ := by
        by_cases special : byte.val % 16 = 15
        · rcases classify byte special with recognized | ignored
          · exact marker found present byte first recognized
          · exact False.elim (significant ignored)
        · exact ordinary extentAll found present (by simpa [first] using special)
      rw [equal]
      exact spec_mono step fun _ out => Or.inr ⟨padding, byte :: tail, offset, source, skipped, advanced, significant, out⟩
  · have done := Nat.le_of_not_gt inside
    rw [ProductionIteratorClosure.exhausted state done, spec_ok]
    exact Or.inl ⟨done, rfl⟩

theorem failure_tail (before after : DataRecords) (error : DataRecordError) (count : Usize)
    (step : StepResult before (.Err error) count (some (.Err error), after)) :
    after.data.val.drop after.offset.val =
      (before.data.val.drop before.offset.val).drop count.val := by
  obtain ⟨_, bytes, _, offset, _, _⟩ := step
  change after.data = before.data at bytes
  change after.offset.val = before.offset.val + count.val at offset
  simp only [bytes, offset, List.drop_drop, Nat.add_comm]

theorem exhausted_after_error (before after : DataRecords) (error : DataRecordError) (count : Usize)
    (step : StepResult before (.Err error) count (some (.Err error), after))
    (terminal : count.val = before.data.val.length - before.offset.val) :
    after.offset = before.data.len ∧ next after = ok (none, after) := by
  obtain ⟨_, bytes, _, offset, progress, limit⟩ := step
  change after.data = before.data at bytes
  change after.offset.val = before.offset.val + count.val at offset
  change before.offset.val < after.offset.val at progress
  change after.offset.val ≤ before.data.val.length at limit
  have endPosition : after.offset.val = before.data.val.length := by omega
  exact ⟨UScalar.eq_of_val_eq (by rw [Slice.len_val, endPosition]),
    ProductionIteratorClosure.exhausted after (by rw [bytes, endPosition])⟩

theorem predicted_raw_error (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15) (error : DataRecordError)
    (predicted : ProductionRawDescriptorPrediction.raw (state.data.val.drop state.offset.val) = .error error) :
    next state ⦃ result =>
      result.1 = some (.Err error) ∧ result.2.data = state.data ∧ result.2.msb_first = state.msb_first ∧
        result.2.offset = state.data.len ∧ next result.2 = ok (none, result.2) ⦄ := by
  let input := state.data.drop state.offset
  have src : input.val = state.data.val.drop state.offset.val := by simp [input, Slice.drop]
  have raw := (ProductionRawDescriptorPrediction.error_exact input error).mp (src ▸ predicted)
  have parsed := ProductionConsumption.raw_error input state.msb_first 0#usize error raw
  apply spec_mono (ordinary_forwards state inside ordinary _ _ parsed)
  intro result step
  have terminal : input.len.val = state.data.val.length - state.offset.val := by
    change input.val.length = _
    rw [src, List.length_drop]
  have finished := exhausted_after_error state result.2 error input.len (by
    have same : (some (.Err error), result.2) = result := Prod.ext step.1.symm rfl
    exact same ▸ step) terminal
  exact ⟨step.1, step.2.1, step.2.2.1, finished⟩

def RecordMetadataWith (semantic : RawDataRecordHeader → ProcessedDataRecordHeader → Prop)
    (state : DataRecords) (record : DataRecord) : Prop :=
    ∃ (offset : Usize) (padding tail : List U8),
      state.data.val.drop state.offset.val = padding ++ tail ∧
      (∀ byte ∈ padding, Skipped byte) ∧ offset.val = state.offset.val + padding.length ∧
      ProductionDib.headerAgrees 10 tail (.Ok record.data_record_header.raw_data_record_header.data_information_block) ∧
      ProductionRawDescriptorPrediction.rawView (.Ok record.data_record_header.raw_data_record_header) =
        ProductionRawDescriptorPrediction.raw tail ∧
      semantic record.data_record_header.raw_data_record_header record.data_record_header.processed_data_record_header

def RecordMetadata (state : DataRecords) (record : DataRecord) : Prop :=
  RecordMetadataWith (fun raw header =>
    ∃ vif, ProductionProcessedMetadataExact.VifWitness raw vif ∧
      ProductionProcessedMetadataExact.observe (.Ok header) = ProductionProcessedMetadataExact.predict raw vif)
    state record

private theorem yielded_metadata_with
    (semantic : RawDataRecordHeader → ProcessedDataRecordHeader → Prop)
    (predict : ∀ input raw header,
      ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw) →
      ProductionProcessedHeader.process raw = ok (.Ok header) → semantic raw header)
    (state : DataRecords) (result : Option Item × DataRecords) (record : DataRecord)
    (observed : CursorOutcome state result) (selected : result.1 = some (.Ok record)) :
    RecordMetadataWith semantic state record := by
  rcases observed with ⟨_, rfl⟩ | ⟨padding, tail, offset, source, skipped, shifted, remaining⟩
  · contradiction
  cases tail with
  | nil =>
    change result = (none, _) at remaining
    rw [remaining] at selected
    contradiction
  | cons byte tail =>
    obtain ⟨_, item, count, step, checked⟩ := remaining
    have same : item = .Ok record := Option.some.inj (step.1.symm.trans selected)
    subst item
    obtain ⟨_, _, rawHeader, processed⟩ := checked
    let input := state.data.drop offset
    let raw := record.data_record_header.raw_data_record_header
    have wired : input.val = byte :: tail := by
      have exactDrop := congrArg (List.drop padding.length) source
      rw [List.drop_drop, List.drop_left] at exactDrop
      simpa [input, Slice.drop, shifted, Nat.add_comm] using exactDrop
    have exactDib := ProductionProcessedMetadataExact.dib_reached input raw rawHeader
    have metadata := predict input raw record.data_record_header.processed_data_record_header rawHeader processed
    have rawPredicted := ProductionRawDescriptorPrediction.raw_correct input
    change ProductionConsumption.rawHeader input ⦃ _ ⦄ at rawPredicted
    rw [rawHeader, spec_ok] at rawPredicted
    exact ⟨offset, padding, byte :: tail, source, skipped, shifted, wired ▸ exactDib,
      wired ▸ rawPredicted, metadata⟩

theorem yielded_metadata (state : DataRecords) (result : Option Item × DataRecords) (record : DataRecord)
    (observed : CursorOutcome state result) (selected : result.1 = some (.Ok record)) :
    RecordMetadata state record := by
  refine yielded_metadata_with _ ?_ state result record observed selected
  intro input raw header parsed processed
  obtain ⟨vif, witness, metadata⟩ := ProductionProcessedMetadataExact.reached input raw parsed
  rw [processed, spec_ok] at metadata
  exact ⟨vif, witness, metadata⟩

def PredictedMetadata (rows : ProductionVifPrediction.HeadRows) (state : DataRecords) (record : DataRecord) : Prop :=
  RecordMetadataWith (fun raw header =>
    (∀ field, raw.value_information_block = some field → ProductionVifPrediction.HeadAt rows field) →
      ProductionProcessedVifPrediction.observe (.Ok header) = ProductionProcessedVifPrediction.predict rows raw)
    state record

theorem yielded_prediction (rows : ProductionVifPrediction.HeadRows)
    (state : DataRecords) (result : Option Item × DataRecords) (record : DataRecord)
    (observed : CursorOutcome state result) (selected : result.1 = some (.Ok record)) :
    PredictedMetadata rows state record := by
  refine yielded_metadata_with _ ?_ state result record observed selected
  intro input raw header parsed processed head
  have checked := ProductionProcessedVifPrediction.reached input raw parsed rows head
  rw [processed, spec_ok] at checked
  exact checked

def ProcessedRejection (rows : ProductionVifPrediction.HeadRows) (input : Slice U8)
    (error : DataRecordError) (count : Nat) : Prop :=
  (∃ raw, ProductionConsumption.rawHeader input = ok (.Ok raw) ∧
    ProductionRawDescriptorPrediction.rawView (.Ok raw) = ProductionRawDescriptorPrediction.raw input.val ∧
    count = input.val.length ∧
    ((∀ field, raw.value_information_block = some field → ProductionVifPrediction.HeadAt rows field) →
      ProductionProcessedVifPrediction.predict rows raw = .Err error)) ∨
    ProductionRawDescriptorPrediction.raw input.val = .error error ∨
    (∃ raw header, ProductionConsumption.rawHeader input = ok (.Ok raw) ∧
      ProductionConsumption.processedHeader raw = ok (.Ok header))

private theorem failure_prediction (rows : ProductionVifPrediction.HeadRows) (input : Slice U8)
    (order : Bool) (error : DataRecordError) (count : Nat) (failed : Failure input order error count) :
    ProcessedRejection rows input error count := by
  cases failed with
  | raw error predicted => exact Or.inr (Or.inl predicted)
  | processed raw error decoded returned =>
    have pureRaw := ProductionRawDescriptorPrediction.raw_correct input
    change ProductionConsumption.rawHeader input ⦃ _ ⦄ at pureRaw
    rw [decoded, spec_ok] at pureRaw
    refine Or.inl ⟨raw, decoded, pureRaw, rfl, fun head => ?_⟩
    have checked := ProductionProcessedVifPrediction.reached input raw decoded rows head
    rw [show ProductionProcessedHeader.process raw = ok (.Err error) from returned, spec_ok] at checked
    exact checked.symm
  | truncated raw header size decoded returned _ _ =>
    exact Or.inr (Or.inr ⟨raw, header, decoded, returned⟩)
  | field raw header size error decoded returned _ _ _ _ =>
    exact Or.inr (Or.inr ⟨raw, header, decoded, returned⟩)

theorem processed_error_from_prediction (rows : ProductionVifPrediction.HeadRows)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (normal : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (error : DataRecordError)
    (decoded : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (head : ∀ field, raw.value_information_block = some field → ProductionVifPrediction.HeadAt rows field)
    (predicted : ProductionProcessedVifPrediction.predict rows raw = .Err error) :
    next state ⦃ StepResult state (.Err error) (state.data.drop state.offset).len ⦄ := by
  let input := state.data.drop state.offset
  have checked := ProductionProcessedVifPrediction.reached input raw decoded rows head
  obtain ⟨returned, processed⟩ := ProductionRecordHeaderTotal.metadata_returns input raw decoded
  rw [show ProductionProcessedHeader.process raw = ok returned from processed, spec_ok, predicted] at checked
  cases returned with
  | Ok header =>
    simp [ProductionProcessedVifPrediction.observe, ProductionProcessedMetadataExact.observe] at checked
  | Err failure =>
    change core.result.Result.Err failure = core.result.Result.Err error at checked
    have same : failure = error := core.result.Result.Err.inj checked
    subst failure
    have rejected : ProductionConsumption.processedHeader raw = ok (.Err error) := processed
    apply spec_mono (ordinary_forwards state inside normal (.Err error) (state.data.drop state.offset).len
      (ProductionConsumption.processed_error input _ _ raw error decoded rejected))
    rintro ⟨result, after⟩ step
    exact step

theorem primary_error_from_prediction
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (normal : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (error : DataRecordError)
    (decoded : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (covered : ∀ field, raw.value_information_block = some field → ProductionProcessedVifPrediction.PrimaryAt field)
    (predicted : ProductionProcessedVifPrediction.predict ProductionProcessedVifPrediction.primaryRows raw = .Err error) :
    next state ⦃ StepResult state (.Err error) (state.data.drop state.offset).len ⦄ :=
  processed_error_from_prediction _ state inside normal raw error decoded
    (fun field present => ProductionProcessedVifPrediction.primary_head field (covered field present)) predicted

#print axioms primary_error_from_prediction
#print axioms processed_error_from_prediction

def PredictedRejection (rows : ProductionVifPrediction.HeadRows) (state : DataRecords)
    (result : Option Item × DataRecords) : Prop :=
  ∀ error, result.1 = some (.Err error) →
    ∃ padding tail offset count,
      state.data.val.drop state.offset.val = padding ++ tail ∧
      (∀ byte ∈ padding, Skipped byte) ∧ offset.val = state.offset.val + padding.length ∧
      StepResult {state with offset} (.Err error) count result ∧
      ProcessedRejection rows (state.data.drop offset) error count.val

theorem rejected_prediction (rows : ProductionVifPrediction.HeadRows) (state : DataRecords)
    (result : Option Item × DataRecords) (observed : CursorOutcome state result) :
    PredictedRejection rows state result := by
  intro error selected
  rcases observed with ⟨_, rfl⟩ | ⟨padding, tail, offset, source, skipped, shifted, remaining⟩
  · contradiction
  cases tail with
  | nil =>
    change result = (none, _) at remaining
    rw [remaining] at selected
    contradiction
  | cons byte tail =>
    obtain ⟨_, ⟨item, count, step, failed⟩⟩ := remaining
    have same : item = .Err error := Option.some.inj (step.1.symm.trans selected)
    subst item
    exact ⟨padding, byte :: tail, offset, count, source, skipped, shifted, step,
      failure_prediction rows _ _ _ _ failed⟩

def PredictionOutcome (rows : ProductionVifPrediction.HeadRows)
    (state : DataRecords) (result : Option Item × DataRecords) : Prop :=
  CursorOutcome state result ∧ PredictedRejection rows state result ∧
    ∀ record, result.1 = some (.Ok record) → PredictedMetadata rows state record

theorem every_offset_with_prediction (extent : ∀ kind, CodingExtent kind)
    (rows : ProductionVifPrediction.HeadRows) (state : DataRecords) :
    next state ⦃ PredictionOutcome rows state ⦄ :=
  spec_mono (every_offset extent state) (fun outcome cursor =>
    ⟨cursor, rejected_prediction rows state outcome cursor, fun record selected => yielded_prediction rows state outcome record cursor selected⟩)

#print axioms every_offset_with_prediction

def MetadataOutcome (state : DataRecords) (result : Option Item × DataRecords) : Prop :=
  CursorOutcome state result ∧
    ∀ record, result.1 = some (.Ok record) → RecordMetadata state record

theorem every_offset_with_metadata (extent : ∀ kind, CodingExtent kind) (state : DataRecords) :
    next state ⦃ MetadataOutcome state ⦄ :=
  spec_mono (every_offset extent state) (fun outcome cursor =>
    ⟨cursor, fun record selected => yielded_metadata state outcome record cursor selected⟩)

#print axioms yielded_metadata

end ProductionRecordRecovery
