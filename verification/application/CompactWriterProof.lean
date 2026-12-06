import ProductionExpand

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionCompactCopy

def agrees (output bytes : Slice U8) (written : Usize)
    (result : core.result.Result Usize m_bus_core.ApplicationLayerError × Slice U8) : Prop :=
  match result.1 with
  | .Ok next =>
    next.val = written.val + bytes.val.length ∧
    next.val ≤ output.val.length ∧
    result.2.val = output.val.take written.val ++ bytes.val ++ output.val.drop next.val
  | .Err error =>
    error = .OutputBufferTooSmall ∧ output.val.length < written.val + bytes.val.length ∧ result.2 = output

theorem copy_exact (output : Slice U8) (written : Usize) (bytes : Slice U8) :
    compact.copy_descriptor_bytes output written bytes ⦃ agrees output bytes written ⦄ := by
  unfold compact.copy_descriptor_bytes
  step as ⟨checked, checkedSpec⟩
  cases checked with
  | none =>
    simp at checkedSpec
    have bound : output.val.length ≤ Usize.max := by scalar_tac
    simp [agrees, spec_ok, show output.val.length < written.val + bytes.val.length by omega]
  | some ending =>
    have endingVal : ending.val = written.val + bytes.val.length := checkedSpec.2.1
    change (do
      let (slot, writeBack) ← core.slice.Slice.get_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) output ⟨written, ending⟩
      match slot with
      | none => ok (core.result.Result.Err m_bus_core.ApplicationLayerError.OutputBufferTooSmall, writeBack none)
      | some slot =>
        let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slot bytes
        ok (core.result.Result.Ok ending, writeBack (some copied))) ⦃ agrees output bytes written ⦄
    change (do
      let (slot, writeBack) ← core.slice.index.SliceIndexRangeUsizeSlice.get_mut ⟨written, ending⟩ output
      match slot with
      | none => ok (core.result.Result.Err m_bus_core.ApplicationLayerError.OutputBufferTooSmall, writeBack none)
      | some slot =>
        let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slot bytes
        ok (core.result.Result.Ok ending, writeBack (some copied))) ⦃ agrees output bytes written ⦄
    have order : written ≤ ending := by scalar_tac
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get_mut
    by_cases fitsVal : ending.val ≤ output.val.length
    · have rangeOk : written ≤ ending ∧ ending.val ≤ output.length := ⟨order, fitsVal⟩
      rw [ite_eq_left rangeOk]
      rw [Aeneas.Std.bind_ok]
      have enough : bytes.val.length ≤ output.val.length - written.val := by omega
      have span : ending.val - written.val = bytes.val.length := by omega
      have slotLen : (Slice.from (output.val.slice written.val ending.val) (by scalar_tac)).len =
          bytes.len := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length, Slice.from_val]
        rw [List.slice_length, span, Nat.min_eq_right enough]
      let slot : Slice U8 := Slice.from (output.val.slice written.val ending.val) (by scalar_tac)
      let update (copied : Slice U8) : Slice U8 :=
        if h : copied.length = ending.val - written.val then
          Slice.from (output.val.setSlice! written.val copied.val) (by simp)
        else output
      change (do
        let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slot bytes
        ok (core.result.Result.Ok ending, update copied)) ⦃ agrees output bytes written ⦄
      have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 slot bytes = ok bytes := by
        unfold core.slice.Slice.copy_from_slice
        exact ite_eq_left slotLen
      rw [copy, Aeneas.Std.bind_ok]
      change ok (core.result.Result.Ok ending, update bytes) ⦃ agrees output bytes written ⦄
      rw [spec_ok]
      unfold update
      rw [dite_eq_left span.symm]
      exact ⟨endingVal, fitsVal, by
        rw [Slice.from_val]
        simp only [List.setSlice!, Nat.min_eq_left enough, List.take_length]
        rw [endingVal]⟩
    · have rangeBad : ¬ (written ≤ ending ∧ ending.val ≤ output.length) := fun h => fitsVal h.2
      rw [ite_eq_right rangeBad]
      rw [Aeneas.Std.bind_ok]
      change ok (core.result.Result.Err m_bus_core.ApplicationLayerError.OutputBufferTooSmall,
        output) ⦃ agrees output bytes written ⦄
      rw [spec_ok]
      exact ⟨rfl, by omega, rfl⟩

#print axioms copy_exact

end ProductionCompactCopy

namespace ProductionCompactWriter

noncomputable abbrev nextRecord :=
  compact.FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next

theorem exhausted (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (next : nextRecord records = ok (none, final)) :
    compact.write_remaining remaining records output written =
      ok (core.result.Result.Ok (written, remaining), final, output) := by
  unfold nextRecord at next
  rw [compact.write_remaining.eq_def, next]
  simp

theorem malformed (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (error : variable_user_data.DataRecordError)
    (next : nextRecord records = ok (some (.Err error), final)) :
    compact.write_remaining remaining records output written =
      ok (core.result.Result.Err (.InvalidPayload (toStr "format descriptor")), final, output) := by
  unfold nextRecord at next
  rw [compact.write_remaining.eq_def, next]
  simp

def coding (record : compact.FormatRecord) : data_information.DataFieldCoding :=
  (record.header.data_information.map (·.data_field_coding)).getD
    (.SpecialFunctions .ManufacturerSpecific)

theorem step (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (record : compact.FormatRecord)
    (next : nextRecord records = ok (some (.Ok record), final)) :
    compact.write_remaining remaining records output written = (do
      let size ← data_information.DataFieldCoding.data_size (coding record) remaining
      match size with
      | none => ok (core.result.Result.Err .InsufficientData, final, output)
      | some size =>
        let value ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          remaining ⟨size⟩
        match value with
        | none => ok (core.result.Result.Err .InsufficientData, final, output)
        | some value =>
          let (first, output1) ← compact.copy_descriptor_bytes output written record.raw_bytes
          match first with
          | .Ok newWritten =>
            let (second, output2) ← compact.copy_descriptor_bytes output1 newWritten value
            match second with
            | .Ok newWritten =>
              let rest ← core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                remaining ⟨size⟩
              match rest with
              | none => ok (core.result.Result.Err .InsufficientData, final, output2)
              | some rest => compact.write_remaining rest final output2 newWritten
            | .Err _ => ok (core.result.Result.Err .OutputBufferTooSmall, final, output2)
          | .Err _ => ok (core.result.Result.Err .OutputBufferTooSmall, final, output1)) := by
  unfold nextRecord at next
  rw [compact.write_remaining.eq_def, next]
  rw [Aeneas.Std.bind_ok]
  cases h : record.header.data_information <;>
    simp [h, coding, lift, core.option.Option.as_ref, core.option.Option.map,
      core.option.Option.unwrap_or,
      compact.write_remaining.closure.Insts.CoreOpsFunctionFnOnceTupleShared3DataInformationDataFieldCoding.call_once] <;>
    rfl

#print axioms exhausted
#print axioms malformed
#print axioms step

end ProductionCompactWriter

namespace ProductionCompactCopy

def writesPair (output first second : Slice U8) (written : Usize)
    (result : core.result.Result Usize m_bus_core.ApplicationLayerError × Slice U8) : Prop :=
  let middle := written.val + first.val.length
  let ending := middle + second.val.length
  match result.1 with
  | .Ok next =>
    next.val = ending ∧ ending ≤ output.val.length ∧
    result.2.val = output.val.take written.val ++ first.val ++ second.val ++ output.val.drop ending
  | .Err error =>
    error = .OutputBufferTooSmall ∧ output.val.length < ending ∧
    result.2.val =
      if middle ≤ output.val.length then
        output.val.take written.val ++ first.val ++ output.val.drop middle
      else output.val

theorem copy_pair_exact (output first second : Slice U8) (written : Usize) :
    (do
      let (result, out) ← compact.copy_descriptor_bytes output written first
      match result with
      | .Ok middle => compact.copy_descriptor_bytes out middle second
      | .Err e => ok (core.result.Result.Err e, out)) ⦃ writesPair output first second written ⦄ := by
  apply spec_bind (copy_exact output written first)
  rintro ⟨result, out⟩ firstSpec
  cases result with
  | Err e =>
    change agrees output first written (.Err e, out) at firstSpec
    obtain ⟨error, beyond, unchanged⟩ := firstSpec
    change out = output at unchanged
    subst out
    change spec (ok (.Err e, output)) (writesPair output first second written)
    rw [spec_ok]
    change e = .OutputBufferTooSmall ∧ _ ∧ _
    refine ⟨error, by omega, ?_⟩
    rw [ite_eq_right (by omega : ¬ written.val + first.val.length ≤ output.val.length)]
  | Ok middle =>
    change agrees output first written (.Ok middle, out) at firstSpec
    obtain ⟨offset, fits, bytes⟩ := firstSpec
    have start : written.val ≤ output.val.length := by omega
    have prefixLen : (output.val.take written.val ++ first.val).length = middle.val := by
      rw [List.length_append, List.length_take, Nat.min_eq_left start, offset]
    have outLen : out.val.length = output.val.length := by
      rw [bytes, List.length_append, prefixLen, List.length_drop]
      omega
    change spec (compact.copy_descriptor_bytes out middle second) _
    apply spec_mono (copy_exact out middle second)
    rintro ⟨result, resultOut⟩ secondSpec
    cases result with
    | Err e =>
      change agrees out second middle (.Err e, resultOut) at secondSpec
      obtain ⟨error, beyond, rfl⟩ := secondSpec
      change e = .OutputBufferTooSmall ∧ _ ∧ _
      refine ⟨error, by omega, ?_⟩
      have middleFits : written.val + first.val.length ≤ output.val.length := by omega
      rw [ite_eq_left middleFits, ← offset]
      exact bytes
    | Ok ending =>
      change agrees out second middle (.Ok ending, resultOut) at secondSpec
      obtain ⟨endOffset, endFits, endBytes⟩ := secondSpec
      change ending.val = written.val + first.val.length + second.val.length ∧ _ ∧ _
      refine ⟨by omega, by omega, ?_⟩
      have take : out.val.take middle.val = output.val.take written.val ++ first.val := by
        rw [bytes, ← prefixLen, List.take_append_length]
      have drop : out.val.drop ending.val = output.val.drop ending.val := by
        have prefixBound : (output.val.take written.val ++ first.val).length ≤ ending.val := by
          rw [prefixLen]
          omega
        rw [bytes, List.drop_append, List.drop_eq_nil_of_le prefixBound, List.nil_append, prefixLen,
          List.drop_drop, show middle.val + (ending.val - middle.val) = ending.val by omega]
      rw [endBytes, take, drop, endOffset, offset]

#print axioms copy_pair_exact

end ProductionCompactCopy
