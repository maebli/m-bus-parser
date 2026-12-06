import CompactWriterProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionCompactWriter

theorem size_unavailable (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (record : compact.FormatRecord)
    (next : nextRecord records = ok (some (.Ok record), final))
    (size : data_information.DataFieldCoding.data_size (coding record) remaining = ok none) :
    compact.write_remaining remaining records output written =
      ok (core.result.Result.Err .InsufficientData, final, output) := by
  rw [step remaining records final output written record next, size]
  simp

theorem size_exceeds_input (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (record : compact.FormatRecord) (size : Usize)
    (next : nextRecord records = ok (some (.Ok record), final))
    (decoded : data_information.DataFieldCoding.data_size (coding record) remaining = ok (some size))
    (oversize : ¬ size.val ≤ remaining.length) :
    compact.write_remaining remaining records output written =
      ok (core.result.Result.Err .InsufficientData, final, output) := by
  rw [step remaining records final output written record next, decoded]
  simp only [Aeneas.Std.bind_ok]
  change (do
    let value ← core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨size⟩ remaining
    _) = _
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get
  rw [ite_eq_right oversize]
  simp

noncomputable def writerCopies (output first second : Slice U8) (written : Usize) :
    Result (core.result.Result Usize m_bus_core.ApplicationLayerError × Slice U8) := do
  let (result, out) ← compact.copy_descriptor_bytes output written first
  match result with
  | .Ok middle => compact.copy_descriptor_bytes out middle second
  | .Err e => ok (.Err e, out)

theorem valid_size (remaining : Slice U8) (records final : compact.FormatRecords)
    (output : Slice U8) (written : Usize) (record : compact.FormatRecord) (size : Usize)
    (next : nextRecord records = ok (some (.Ok record), final))
    (decoded : data_information.DataFieldCoding.data_size (coding record) remaining = ok (some size))
    (fits : size.val ≤ remaining.length) :
    compact.write_remaining remaining records output written = (do
      let (result, out) ← writerCopies output record.raw_bytes
        (Slice.from (remaining.val.take size.val) (by scalar_tac)) written
      match result with
      | .Ok ending => compact.write_remaining (remaining.drop size) final out ending
      | .Err _ => ok (core.result.Result.Err .OutputBufferTooSmall, final, out)) := by
  rw [step remaining records final output written record next, decoded, Aeneas.Std.bind_ok]
  have source :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) remaining ⟨size⟩ =
        ok (some (Slice.from (remaining.val.take size.val) (by scalar_tac))) := by
    change core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨size⟩ remaining = _
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.get
    rw [ite_eq_left fits]
    simp [List.slice]
  have suffix :
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) remaining ⟨size⟩ =
        ok (some (remaining.drop size)) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨size⟩ remaining = _
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
    rw [ite_eq_left fits]
  simp only [source, suffix, Aeneas.Std.bind_ok, writerCopies, Aeneas.Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨tag, out⟩ := result
  cases tag <;> first | rfl | simp

#print axioms size_unavailable
#print axioms size_exceeds_input
#print axioms valid_size

abbrev WriterResult :=
  core.result.Result (Usize × Slice U8) m_bus_core.ApplicationLayerError ×
    compact.FormatRecords × Slice U8

inductive WriterRun : Slice U8 → compact.FormatRecords → Slice U8 → Usize → WriterResult → Prop where
  | exhausted (next : nextRecord records = ok (none, final)) :
      WriterRun remaining records output written (.Ok (written, remaining), final, output)
  | malformed (next : nextRecord records = ok (some (.Err error), final)) :
      WriterRun remaining records output written
        (.Err (.InvalidPayload (toStr "format descriptor")), final, output)
  | noSize (next : nextRecord records = ok (some (.Ok record), final))
      (decoded : (coding record).data_size remaining = ok none) :
      WriterRun remaining records output written (.Err .InsufficientData, final, output)
  | oversize (next : nextRecord records = ok (some (.Ok record), final))
      (decoded : (coding record).data_size remaining = ok (some size))
      (fits : ¬ size.val ≤ remaining.length) :
      WriterRun remaining records output written (.Err .InsufficientData, final, output)
  | capacity (next : nextRecord records = ok (some (.Ok record), final))
      (decoded : (coding record).data_size remaining = ok (some size))
      (fits : size.val ≤ remaining.length)
      (copied : writerCopies output record.raw_bytes
        (Slice.from (remaining.val.take size.val) (by scalar_tac)) written = ok (.Err error, out)) :
      WriterRun remaining records output written (.Err .OutputBufferTooSmall, final, out)
  | advance (next : nextRecord records = ok (some (.Ok record), final))
      (decoded : (coding record).data_size remaining = ok (some size))
      (fits : size.val ≤ remaining.length)
      (copied : writerCopies output record.raw_bytes
        (Slice.from (remaining.val.take size.val) (by scalar_tac)) written = ok (.Ok ending, out))
      (run : WriterRun (remaining.drop size) final out ending result) :
      WriterRun remaining records output written result

theorem run_exact (run : WriterRun remaining records output written result) :
    compact.write_remaining remaining records output written = ok result := by
  induction run with
  | exhausted next => exact exhausted _ _ _ _ _ next
  | malformed next => exact malformed _ _ _ _ _ _ next
  | noSize next decoded => exact size_unavailable _ _ _ _ _ _ next decoded
  | oversize next decoded fits => exact size_exceeds_input _ _ _ _ _ _ _ next decoded fits
  | capacity next decoded fits copied =>
    rw [valid_size _ _ _ _ _ _ _ next decoded fits, copied, Aeneas.Std.bind_ok]
    rfl
  | advance next decoded fits copied _ ih =>
    rw [valid_size _ _ _ _ _ _ _ next decoded fits, copied, Aeneas.Std.bind_ok]
    exact ih

theorem writer_copies_exact (output first second : Slice U8) (written : Usize) :
    writerCopies output first second written ⦃ ProductionCompactCopy.writesPair output first second written ⦄ :=
  ProductionCompactCopy.copy_pair_exact output first second written

theorem writer_copies_returns (output first second : Slice U8) (written : Usize) :
    ∃ result, writerCopies output first second written = ok result ∧
      ProductionCompactCopy.writesPair output first second written result := by
  have spec := writer_copies_exact output first second written
  generalize eq : writerCopies output first second written = result at spec ⊢
  cases result with
  | ret value => exact ⟨value, rfl, (spec_ok value).mp spec⟩
  | vis eff k => exact False.elim ((spec_vis eff k).mp spec)
  | div => exact False.elim (spec_div.mp spec)

theorem finite_run
    (nextReturns : ∀ records, ∃ result, nextRecord records = ok result)
    (nextDecreases : ∀ records record final,
      nextRecord records = ok (some (.Ok record), final) →
        final.remaining.length < records.remaining.length)
    (sizeReturns : ∀ record remaining, ∃ size, (coding record).data_size remaining = ok size)
    (remaining : Slice U8) (records : compact.FormatRecords) (output : Slice U8)
    (written : Usize) :
    ∃ result, WriterRun remaining records output written result := by
  obtain ⟨⟨next, final⟩, nextEq⟩ := nextReturns records
  cases next with
  | none => exact ⟨_, .exhausted nextEq⟩
  | some decoded =>
    cases decoded with
    | Err error => exact ⟨_, .malformed nextEq⟩
    | Ok record =>
      obtain ⟨size, sizeEq⟩ := sizeReturns record remaining
      cases size with
      | none => exact ⟨_, .noSize nextEq sizeEq⟩
      | some size =>
        by_cases fits : size.val ≤ remaining.length
        · obtain ⟨⟨copy, out⟩, copyEq, _⟩ := writer_copies_returns output record.raw_bytes
            (Slice.from (remaining.val.take size.val) (by scalar_tac)) written
          cases copy with
          | Err error => exact ⟨_, .capacity nextEq sizeEq fits copyEq⟩
          | Ok ending =>
            have progress := nextDecreases records record final nextEq
            obtain ⟨result, rest⟩ := finite_run nextReturns nextDecreases sizeReturns
              (remaining.drop size) final out ending
            exact ⟨result, .advance nextEq sizeEq fits copyEq rest⟩
        · exact ⟨_, .oversize nextEq sizeEq fits⟩
termination_by records.remaining.length

theorem expand_writer_returns
    (nextReturns : ∀ records, ∃ result, nextRecord records = ok result)
    (nextDecreases : ∀ records record final,
      nextRecord records = ok (some (.Ok record), final) →
        final.remaining.length < records.remaining.length)
    (sizeReturns : ∀ record remaining, ∃ size, (coding record).data_size remaining = ok size)
    (remaining : Slice U8) (format : compact.FormatFrame) (output : Slice U8) :
    ∃ result,
      WriterRun remaining ⟨format.descriptors⟩ output 0#usize result ∧
      compact.write_descriptors remaining format output = ok (result.1, result.2.2) := by
  obtain ⟨result, run⟩ := finite_run nextReturns nextDecreases sizeReturns
    remaining ⟨format.descriptors⟩ output 0#usize
  exact ⟨result, run, by
    obtain ⟨tag, final, out⟩ := result
    unfold compact.write_descriptors compact.FormatFrame.records
    simp [run_exact run]⟩

#print axioms finite_run
#print axioms expand_writer_returns
#print axioms run_exact
#print axioms writer_copies_exact

end ProductionCompactWriter
