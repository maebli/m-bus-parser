import ProductionHeaderSizeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data

noncomputable section

namespace ProductionConsumption

open ProductionHeaderSize
export ProductionHeaderSize (positive_header_size)

abbrev rawHeader := RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from
abbrev processedHeader := ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

theorem raw_error (data : Slice U8) (order : Bool) (prior : Usize) (err : DataRecordError)
    (failed : rawHeader data = ok (.Err err)) :
    DataRecord.parse data order prior = ok (.Err err, data.len) := by
  simp [DataRecord.parse, failed]

theorem processed_error (data : Slice U8) (order : Bool) (prior : Usize)
    (raw : RawDataRecordHeader) (err : DataRecordError)
    (decoded : rawHeader data = ok (.Ok raw)) (failed : processedHeader raw = ok (.Err err)) :
    DataRecord.parse data order prior = ok (.Err err, data.len) := by
  simp [DataRecord.parse, decoded, failed]

theorem truncated_header (data : Slice U8) (order : Bool) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (decoded : rawHeader data = ok (.Ok raw)) (processedOk : processedHeader raw = ok (.Ok processed))
    (sized : raw.get_size = ok size) (oversized : data.val.length < size.val) :
    DataRecord.parse data order prior = ok (.Err .InsufficientData, data.len) := by
  simp [DataRecord.parse, decoded, processedOk, sized, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, Nat.not_le_of_gt oversized,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

private theorem all_bytes (data : Slice U8) (notEmpty : 0 < data.val.length)
    {α : Type} {first second : α} {count : Usize}
    (returned : ok (first, data.len) = ok (second, count)) :
    0 < count.val ∧ count.val ≤ data.val.length := by
  have equal : data.len = count := congrArg Prod.snd (Result.ok_injective returned)
  rw [← equal]
  simpa [Slice.len] using notEmpty

private theorem sum_positive {header field total : Usize} (positive : 0 < header.val)
    (summed : header + field = ok total) : 0 < total.val := by
  have addition := UScalar.add_equiv header field
  rw [summed] at addition
  have result : total.val = header.val + field.val := by simpa using addition.2.1
  omega

theorem bounds_on_return (data : Slice U8) (order : Bool) (prior count : Usize)
    (result : core.result.Result DataRecord DataRecordError)
    (notEmpty : 0 < data.val.length)
    (returned : DataRecord.parse data order prior = ok (result, count)) :
    0 < count.val ∧ count.val ≤ data.val.length := by
  unfold DataRecord.parse at returned
  obtain ⟨rawOutcome, _, afterRaw⟩ := bind_returned returned
  cases rawOutcome with
  | Err err => exact all_bytes data notEmpty afterRaw
  | Ok raw =>
    obtain ⟨processedOutcome, _, afterProcessed⟩ := bind_returned afterRaw
    cases processedOutcome with
    | Err err => exact all_bytes data notEmpty afterProcessed
    | Ok processed =>
      obtain ⟨header, sized, afterSize⟩ := bind_returned afterProcessed
      by_cases available : header.val ≤ data.val.length
      · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, available,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at afterSize
        obtain ⟨info, _, afterBorrow⟩ := bind_returned afterSize
        obtain ⟨coding, _, afterCoding⟩ := bind_returned afterBorrow
        obtain ⟨field, _, afterField⟩ := bind_returned afterCoding
        cases field with
        | Err err =>
          obtain ⟨declared, _, afterDeclared⟩ := bind_returned afterField
          obtain ⟨candidate, _, afterCandidate⟩ := bind_returned afterDeclared
          cases candidate with
          | none =>
            simp [core.option.Option.filter] at afterCandidate
            rw [← afterCandidate.2]
            simpa [Slice.len] using notEmpty
          | some size =>
            by_cases positive : size ≠ 0#usize
            · have nonzero : 0 < size.val := by
                by_contra! zero
                exact positive (UScalar.eq_of_val_eq (by simp; omega))
              by_cases fits : size.val ≤ data.val.length
              · simp [core.option.Option.filter,
                  DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
                  positive, fits, Slice.len] at afterCandidate
                rw [← afterCandidate.2]
                exact ⟨nonzero, fits⟩
              · simp [core.option.Option.filter,
                  DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
                  positive, fits, Slice.len] at afterCandidate
                rw [← afterCandidate.2]
                simpa [Slice.len] using notEmpty
            · simp [core.option.Option.filter,
                DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
                positive, Slice.len] at afterCandidate
              rw [← afterCandidate.2]
              simpa [Slice.len] using notEmpty
        | Ok field =>
          obtain ⟨relabeled, _, afterRelabel⟩ := bind_returned afterField
          obtain ⟨fieldSize, _, afterFieldSize⟩ := bind_returned afterRelabel
          obtain ⟨total, summed, afterSum⟩ := bind_returned afterFieldSize
          by_cases fits : total.val ≤ data.val.length
          · simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, lift,
              core.option.Option.unwrap_or] at afterSum
            obtain ⟨record, _, produced⟩ := bind_returned afterSum
            have positive := sum_positive (positive_header_size raw header sized) summed
            have equal : total.val = count.val := by
              simpa [Slice.len, fits] using congrArg (fun pair => pair.2.val) (Result.ok_injective produced)
            rw [← equal]
            exact ⟨positive, fits⟩
          · simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, lift,
              core.option.Option.unwrap_or] at afterSum
            obtain ⟨record, _, produced⟩ := bind_returned afterSum
            exact all_bytes data notEmpty produced
      · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, available,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at afterSize
        rw [← afterSize.2]
        simpa [Slice.len] using notEmpty

theorem error_bounds (data : Slice U8) (order : Bool) (prior count : Usize) (err : DataRecordError)
    (notEmpty : 0 < data.val.length)
    (returned : DataRecord.parse data order prior = ok (.Err err, count)) :
    0 < count.val ∧ count.val ≤ data.val.length :=
  bounds_on_return data order prior count (.Err err) notEmpty
    returned

#print axioms error_bounds
#print axioms raw_error
#print axioms processed_error
#print axioms truncated_header
#print axioms bounds_on_return

end ProductionConsumption
