import ProductionWirelessRoot

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessStrip

def chunkAgrees (normalizedPayload : List U8 → List U8) (before : List U8) :
    Option (Slice U8) × FormatAChunks → Prop
  | (none, chunks) => before = [] ∧ chunks.remaining.val = []
  | (some chunk, chunks) => chunk.val ≠ [] ∧
      normalizedPayload before = chunk.val ++ normalizedPayload chunks.remaining.val

def ChunkLaw (normalizedPayload : List U8 → List U8) : Prop :=
  ∀ chunks : FormatAChunks,
    FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next chunks
      ⦃ chunkAgrees normalizedPayload chunks.remaining.val ⦄

def normalizedFrame (normalizedPayload : List U8 → List U8) (wire : List U8) : List U8 :=
  let payload := normalizedPayload (wire.drop 12)
  let length := ((wire.drop 1).take 9).length + payload.length
  U8.ofNatCore (length % 256) (by apply Nat.mod_lt; decide) :: (wire.drop 1).take 9 ++ payload

theorem rejected_for_capacity (data output : Slice U8)
    (short : output.val.length < data.val.length) :
    strip_format_a_crcs data output = ok (none, output) := by
  have tooSmall : output.len < data.len := by simpa [UScalar.lt_equiv, Slice.len] using short
  simp [strip_format_a_crcs, tooSmall]

theorem rejected_for_header (data output : Slice U8)
    (invalid : validate_format_a_header data = ok none)
    (residual : core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      (Slice U8) none = ok none) :
    strip_format_a_crcs data output = ok (none, output) := by
  by_cases small : output.len < data.len <;>
    simp [strip_format_a_crcs, small, invalid,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, residual]

private theorem setSlice_prefix {base writtenPrefix chunk : List U8}
    (fits : writtenPrefix.length + chunk.length ≤ base.length) :
    (writtenPrefix ++ base.drop writtenPrefix.length).setSlice! writtenPrefix.length chunk =
      (writtenPrefix ++ chunk) ++ base.drop (writtenPrefix.length + chunk.length) := by
  simp only [List.setSlice!, List.length_append, List.length_drop]
  rw [show min chunk.length (writtenPrefix.length + (base.length - writtenPrefix.length) - writtenPrefix.length) =
    chunk.length by omega]
  simp [List.drop_append, List.drop_drop, List.append_assoc]

theorem strip_loop_correct (normalizedPayload : List U8 → List U8) (output : Slice U8) (length : Usize) (iter : FormatAChunks)
    (inputs : ChunkLaw normalizedPayload) (emptyPayload : normalizedPayload [] = [])
    (inside : length.val + (normalizedPayload iter.remaining.val).length ≤ output.val.length) :
    strip_format_a_crcs_loop output length iter ⦃ (written : Slice U8) (stop : Usize) =>
      let expected := output.val.take length.val ++ normalizedPayload iter.remaining.val
      stop.val = expected.length ∧ written.val = expected ++ output.val.drop expected.length ⦄ := by
  let expected := output.val.take length.val ++ normalizedPayload iter.remaining.val
  have fits : expected.length ≤ output.val.length := by simp [expected]; omega
  change _ ⦃ (written : Slice U8) (stop : Usize) =>
    stop.val = expected.length ∧ written.val = expected ++ output.val.drop expected.length ⦄
  unfold strip_format_a_crcs_loop
  apply loop.spec_decr_nat (fun (_, _, iter) => (normalizedPayload iter.remaining.val).length)
    (fun (written, stop, iter) => ∃ writtenPrefix : List U8,
      writtenPrefix.length = stop.val ∧ written.val = writtenPrefix ++ output.val.drop writtenPrefix.length ∧
      writtenPrefix ++ normalizedPayload iter.remaining.val = expected)
  · rintro ⟨written, stop, iter⟩ ⟨writtenPrefix, stopEq, writtenEq, expectedEq⟩
    unfold strip_format_a_crcs_loop.body
    apply spec_bind (inputs iter)
    rintro ⟨item, next⟩ agrees
    cases item with
    | none =>
      have empty : iter.remaining.val = [] := agrees.1
      have prefixEq : writtenPrefix = expected := by simpa [empty, emptyPayload] using expectedEq
      simp [spec_ok, WP.uncurry', ← prefixEq, ← stopEq, writtenEq]
    | some chunk =>
      have bytes := agrees.2
      have progress : 0 < chunk.val.length := by cases h : chunk.val <;> simp_all [chunkAgrees]
      have chunkFits : writtenPrefix.length + chunk.val.length ≤ output.val.length := by
        have lengths := congrArg List.length expectedEq
        simp [bytes] at lengths
        omega
      have writtenLength : written.val.length = output.val.length := by
        simp [writtenEq]; omega
      step
      step
      step
      · scalar_tac
      step
      refine ⟨⟨writtenPrefix ++ chunk.val, ?_, ?_, ?_⟩, ?_⟩
      · simp [stopEq, length1_post]
      · rw [s_post2, Slice.setSlice!_val, s1_post, writtenEq, ← stopEq]
        simpa only [List.length_append] using setSlice_prefix chunkFits
      · simpa [bytes, List.append_assoc] using expectedEq
      · rw [bytes, List.length_append]; omega
  · refine ⟨output.val.take length.val, by simp; omega, ?_, rfl⟩
    simp [Nat.min_eq_left (show length.val ≤ output.val.length by omega)]

theorem strip_format_a_success (data output : Slice U8)
    (normalizedPayload : List U8 → List U8)
    (next : ChunkLaw normalizedPayload) (empty : normalizedPayload [] = [])
    (bounded : ∀ bytes, (normalizedPayload bytes).length ≤ bytes.length)
    (capacity : data.val.length ≤ output.val.length)
    (valid : validate_format_a_header data = ok (some ())) (long : 12 ≤ data.val.length) :
    strip_format_a_crcs data output ⦃ (returned : Option (Slice U8)) (written : Slice U8) =>
      (∃ bytes, returned = some bytes ∧ bytes.val = normalizedFrame normalizedPayload data.val) ∧
        written.val = normalizedFrame normalizedPayload data.val ++
          output.val.drop (normalizedFrame normalizedPayload data.val).length ⦄ := by
  have enough : ¬ output.len < data.len := by scalar_tac
  unfold strip_format_a_crcs
  simp only [enough, ite_false, valid,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step
  step
  step
  step
  rename_i index_mut_back
  let rawPrefix := data.val.take 10
  let payload := normalizedPayload (data.val.drop 12)
  have prefixSize : rawPrefix.length = 10 := by simp [rawPrefix]; omega
  have payloadFits : payload.length ≤ data.val.length - 12 := by
    simpa only [List.length_drop] using bounded (data.val.drop 12)
  have initial : (index_mut_back s2).val = rawPrefix ++ output.val.drop 10 := by
    rw [o_post2, s2_post, s1_post]
    change output.val.setSlice! 0 rawPrefix = _
    simp [List.setSlice!, prefixSize, Nat.min_eq_left (show 10 ≤ output.val.length by omega)]
  have initialSize : (index_mut_back s2).val.length = output.val.length := by
    simp [initial, prefixSize]; omega
  have inside : (10#usize : Usize).val + (normalizedPayload s3.val).length ≤
      (index_mut_back s2).val.length := by
    rw [initialSize, s3_post]
    scalar_tac
  apply spec_bind (strip_loop_correct normalizedPayload _ _ _ next empty inside)
  rintro ⟨before, stop⟩ ⟨stopEq, beforeEq⟩
  have front : (index_mut_back s2).val.take 10 = rawPrefix := by
    simpa only [initial, prefixSize] using List.take_left (l₁ := rawPrefix) (l₂ := output.val.drop 10)
  have stopSize : stop.val = 10 + payload.length := by
    simpa [front, s3_post, prefixSize, payload] using stopEq
  have tail : (index_mut_back s2).val.drop stop.val = output.val.drop stop.val := by
    rw [initial, List.drop_append, prefixSize]
    simp [List.drop_drop, stopSize, prefixSize]
  have copied : before.val = rawPrefix ++ payload ++ output.val.drop stop.val := by
    rw [← stopEq, tail] at beforeEq
    change before.val = (index_mut_back s2).val.take 10 ++ normalizedPayload s3.val ++ output.val.drop stop.val at beforeEq
    simpa only [front, s3_post] using beforeEq
  have beforeSize : before.val.length = output.val.length := by
    simp [copied, prefixSize, stopSize]; omega
  step as ⟨encoded, encodedEq, _⟩
  simp only [lift, bind_ok]
  step
  have castEq : UScalar.cast .U8 encoded =
      U8.ofNatCore ((9 + payload.length) % 256) (Nat.mod_lt _ (by decide)) := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, U8.ofNatCore_val_eq]
    congr 1
    omega
  have finalSize : (normalizedFrame normalizedPayload data.val).length = stop.val := by
    simp [normalizedFrame, stopSize, payload]
    omega
  have finalBytes : output3.val = normalizedFrame normalizedPayload data.val ++ output.val.drop stop.val := by
    rw [output3_post, Slice.set_val_eq, copied, castEq]
    cases h : rawPrefix with
    | nil => simp [h] at prefixSize
    | cons first rest =>
      have restEq : rest = (data.val.drop 1).take 9 := by
        have eq := congrArg (List.drop 1) h
        simpa [rawPrefix, List.drop_take] using eq.symm
      simp [restEq, normalizedFrame, payload, List.append_assoc, Nat.min_eq_left (show 9 ≤ data.val.length - 1 by omega)]
  have finalBound : stop.val ≤ output3.length := by
    simp [finalBytes, finalSize]
  step
  have taken : s4.val = normalizedFrame normalizedPayload data.val := by
    simpa [List.slice, finalBytes, ← finalSize] using s4_post
  simp [taken, finalBytes, finalSize]

#print axioms rejected_for_capacity
#print axioms rejected_for_header
#print axioms strip_format_a_success

end ProductionWirelessStrip
