import IteratorOnMetadata
import ProcessedOnRecordMetadata

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionMetadataIterator
open ProductionRecordIterator ProductionProcessedHeader

theorem processed_value_record (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (dif : DataInformation) (headerSize used : Usize) (field relabelled : Data)
    (record : DataRecord)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decodedValue : values vib = ok (.Ok value))
    (decodedDif : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok dif))
    (sized : raw.get_size = ok headerSize)
    (fieldDecoded : (adjusted vib dif).data_field_coding.parse_with_order
      ((state.data.drop state.offset).drop headerSize) state.msb_first = ok (.Ok field))
    (relabel : DataRecord.proof_relabel_data field ⟨some (adjusted vib dif), some value⟩ state.msb_first =
      ok relabelled)
    (size : relabelled.get_size = ok used)
    (fits : headerSize.val + used.val ≤ (state.data.drop state.offset).val.length)
    (assembled : DataRecord.assemble raw ⟨some (adjusted vib dif), some value⟩ relabelled
      (Slice.from ((state.data.drop state.offset).val.take (headerSize.val + used.val)) (by scalar_tac)) =
        ok record) :
    next state ⦃ fun (result, after) =>
      result = some (.Ok record) ∧ after.data = state.data ∧ after.msb_first = state.msb_first ∧
      after.offset.val = state.offset.val + headerSize.val + used.val ∧
      state.offset.val < after.offset.val ∧ after.offset.val ≤ state.data.val.length ⦄ := by
  let data := state.data.drop state.offset
  let processed : ProcessedDataRecordHeader := ⟨some (adjusted vib dif), some value⟩
  have metadata : process raw = ok (.Ok processed) := by
    rw [with_value raw vib present value decodedValue, decodedDif, bind_ok]
  change headerSize.val + used.val ≤ data.val.length at fits
  have bounded : headerSize.val ≤ data.val.length := by omega
  have sumFits : headerSize.val + used.val ≤ Usize.max := by
    exact fits.trans data.property
  have exactSum := Usize.add_spec (x := headerSize) (y := used) sumFits
  cases sum : headerSize + used with
  | div => simp [sum] at exactSum
  | vis _ _ => simp [sum] at exactSum
  | ret total =>
    have totalVal : total.val = headerSize.val + used.val := by
      rw [sum] at exactSum
      exact (spec_ok total).mp exactSum
    have totalFits : total.val ≤ data.val.length := by omega
    let recordBytes := Slice.from (data.val.take total.val) (by scalar_tac)
    have getPrefix :
        core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) data ⟨total⟩ = ok (some recordBytes) := by
      change core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨total⟩ data = _
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.get
      rw [ite_eq_left totalFits]
      simp [recordBytes, List.slice]
    have exactBytes : recordBytes.val.length = headerSize.val + used.val := by
      simp only [recordBytes, Slice.from_val, List.length_take, totalVal]
      exact Nat.min_eq_left fits
    have assembly : DataRecord.assemble raw ⟨some (adjusted vib dif), some value⟩ relabelled recordBytes = ok record := by
      simpa [recordBytes, totalVal, processed, data] using assembled
    have parsed : DataRecord.parse data state.msb_first 0#usize = ok (.Ok record, recordBytes.len) := by
      unfold DataRecord.parse
      change RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from data = ok (.Ok raw) at header
      rw [header, bind_ok]
      unfold process at metadata
      change (adjusted vib dif).data_field_coding.parse_with_order
        (data.drop headerSize) state.msb_first = ok (.Ok field) at fieldDecoded
      have getSuffix :
          core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data ⟨headerSize⟩ =
            ok (some (data.drop headerSize)) := by
        change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨headerSize⟩ data = _
        unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
        rw [ite_eq_left bounded]
      simp only [metadata, sized, bind_ok, getSuffix, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, processed, core.option.Option.as_ref,
        core.option.Option.map_or,
        DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding.call_once]
      rw [fieldDecoded, bind_ok]
      simp only [relabel, size, sum, getPrefix, assembly, core.option.Option.unwrap_or, lift, bind_ok]
    apply spec_mono (ordinary_forwards state inside ordinary _ _ parsed)
    rintro ⟨result, after⟩ ⟨itemEq, bytes, order, cursor, progress, limit⟩
    refine ⟨itemEq, bytes, order, ?_, progress, limit⟩
    rw [cursor, Slice.len_val]
    change state.offset.val + recordBytes.val.length = _
    rw [exactBytes, Nat.add_assoc]

#print axioms processed_value_record

end ProductionMetadataIterator
