import ConsumptionOnIterator
import ProcessedOnRecordMetadata
import AssemblyOnRecordMetadata

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionWholeFieldRecord

noncomputable def fieldResult (input : Slice U8) (order : Bool) (raw : RawDataRecordHeader)
    (info : ProcessedDataRecordHeader) (coding : DataFieldCoding) (size : Usize)
    (field : core.result.Result Data DataRecordError) :
    Result (core.result.Result DataRecord DataRecordError × Usize) := do
  match field with
  | .Ok value =>
    let relabelled ← DataRecord.proof_relabel_data value info order
    let used ← relabelled.get_size
    let count ← size + used
    let bytes ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) input ⟨count⟩
    let recordBytes := bytes.getD input
    ok (.Ok ⟨⟨raw, info⟩, relabelled, recordBytes⟩, recordBytes.len)
  | .Err error =>
    let width ← coding.data_size (input.drop size)
    let available := input.len
    let count := (width.bind (fun length => Usize.checked_add length size)).filter
      (fun total => total != 0#usize && total ≤ available)
    ok (.Err error, count.getD available)

theorem parse_with_field (input : Slice U8) (order : Bool) (prior size : Usize)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (dif : DataInformation)
    (header : ProductionConsumption.rawHeader input = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedValue : ProductionProcessedHeader.values vib = ok (.Ok value))
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok size) (bounded : size.val ≤ input.val.length)
    (field : core.result.Result Data DataRecordError)
    (returned : (ProductionProcessedHeader.adjusted vib dif).data_field_coding.parse_with_order
      (input.drop size) order = ok field) :
    DataRecord.parse input order prior = fieldResult input order raw
      ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
      (ProductionProcessedHeader.adjusted vib dif).data_field_coding size field := by
  let processed : ProcessedDataRecordHeader := ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩
  have metadata : ProductionProcessedHeader.process raw = ok (.Ok processed) := by
    rw [ProductionProcessedHeader.with_value raw vib present value decodedValue, decodedDif, bind_ok]
  have suffix :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input ⟨size⟩ =
        ok (some (input.drop size)) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨size⟩ input = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
    rw [ite_eq_left bounded]
  unfold ProductionConsumption.rawHeader at header
  unfold ProductionProcessedHeader.process at metadata
  unfold DataRecord.parse
  simp only [header, metadata, sized, bind_ok, suffix, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, processed, core.option.Option.as_ref,
    core.option.Option.map_or,
    DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding.call_once,
    returned]
  cases field with
  | Ok field =>
    simp [fieldResult, core.option.Option.unwrap_or, lift, RecordAssembly.assemble_correct, Option.getD]
    congr 1
    funext decoded
    congr 1
    funext used
    congr 1
    funext count
    congr 1
    funext bytes
    cases bytes <;> rfl
  | Err error =>
    simp only [fieldResult]
    congr 1
    funext width
    cases width with
    | none => simp [core.option.Option.and_then, core.option.Option.filter, Option.bind, Option.filter, Option.getD]
    | some length =>
      unfold core.option.Option.and_then
      simp only [DataRecord.parse.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once, bind_ok]
      cases count : Usize.checked_add length size with
      | none => simp [core.option.Option.filter, count, Option.bind, Option.filter, Option.getD]
      | some total =>
        simp only [core.option.Option.filter, Option.bind, Option.filter,
          DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once, count]
        by_cases nonzero : total ≠ 0#usize
        · by_cases fits : total ≤ input.len <;> simp [nonzero, fits, Option.getD]
        · simp [nonzero]

end ProductionWholeFieldRecord
