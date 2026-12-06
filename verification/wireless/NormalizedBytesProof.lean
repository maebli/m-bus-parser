import CompatibleFrameProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

def normalizedPayload (wire : List U8) : List U8 :=
  let count := chunkLength wire
  if count = 0 then wire else wire.take count ++ normalizedPayload (wire.drop (count + 2))
termination_by wire.length
decreasing_by
  have fits := chunkLength_fits wire ‹chunkLength wire ≠ 0›
  simp only [List.length_drop]
  omega

theorem normalizedPayload_length (wire : List U8) :
    (normalizedPayload wire).length + removedBytes wire = wire.length := by
  rw [normalizedPayload.eq_1 wire, removedBytes.eq_1 wire]
  by_cases empty : chunkLength wire = 0
  · simp [empty]
  · have fits := chunkLength_fits wire empty
    have tail := normalizedPayload_length (wire.drop (chunkLength wire + 2))
    simp only [empty, ↓reduceIte, List.length_append, List.length_take, List.length_drop] at *
    omega
termination_by wire.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem normalizedPayload_empty : normalizedPayload [] = [] := by
  rw [normalizedPayload.eq_1]
  simp [chunkLength, candidate]

def chunkAgrees (before : List U8) : Option (Slice U8) × FormatAChunks → Prop
  | (none, chunks) => before = [] ∧ chunks.remaining.val = []
  | (some chunk, chunks) => chunk.val ≠ [] ∧
      normalizedPayload before = chunk.val ++ normalizedPayload chunks.remaining.val

theorem next_chunk_correct (chunks : FormatAChunks) :
    FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next chunks
      ⦃ chunkAgrees chunks.remaining.val ⦄ := by
  unfold FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next
  simp [core.slice.Slice.is_empty]
  by_cases empty : chunks.remaining.val = []
  · simp [empty, spec_ok, chunkAgrees]
  · simp [empty]
    step
    have zero : length.val = 0 ↔ chunkLength chunks.remaining.val = 0 := by rw [length_post]
    by_cases exhausted : chunkLength chunks.remaining.val = 0
    · simp [zero, exhausted, lift, chunkAgrees, empty, normalizedPayload.eq_1 chunks.remaining.val]
      change normalizedPayload [] = []
      exact normalizedPayload_empty
    · have fits := chunkLength_fits chunks.remaining.val exhausted
      simp [zero, exhausted]
      step
      step
      step
      have front : s1.val = chunks.remaining.val.take (chunkLength chunks.remaining.val) := by
        simpa [List.slice, length_post] using s1_post
      have tail : s.val = chunks.remaining.val.drop (chunkLength chunks.remaining.val + 2) := by
        simpa [i_post, length_post] using s_post
      simp [chunkAgrees, front, tail, normalizedPayload.eq_1 chunks.remaining.val, exhausted, empty]

private def unread (iterator : core.slice.iter.Iter U8) : List U8 :=
  iterator.slice.val.drop iterator.i

private theorem slice_next_correct (iterator : core.slice.iter.Iter U8) :
    core.slice.iter.IteratorSliceIter.next iterator ⦃ (item : Option U8) (next : core.slice.iter.Iter U8) =>
      item = (unread iterator).head? ∧ unread next = (unread iterator).drop 1 ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases inside : iterator.i < iterator.slice.val.length
  · simp [inside, spec_ok, unread, List.head?_eq_getElem?, List.drop_drop]
    exact Slice.getElem_Nat_eq iterator.slice iterator.i inside
  · have empty : unread iterator = [] := by
      simp [unread, List.drop_eq_nil_iff.mpr (by omega : iterator.slice.val.length ≤ iterator.i)]
    simp [inside, spec_ok, empty]

def iteratorBytes (iterator : FormatABytes) : List U8 :=
  iterator.length_byte.toList ++ unread iterator.current ++ normalizedPayload iterator.chunks.remaining.val

def tracks (iterator : FormatABytes) (bytes : List U8) : Prop :=
  iteratorBytes iterator = bytes ∧ iterator.remaining.val = bytes.length

private theorem emitted (bytes : List U8) (head : U8) (found : bytes[0]? = some head) :
    bytes.head? = some head ∧ bytes = head :: bytes.drop 1 := by
  cases bytes <;> simp_all

theorem iterator_next_correct (iterator : FormatABytes)
    (tracked : iterator.remaining.val = (iteratorBytes iterator).length) :
    FormatABytes.Insts.CoreIterTraitsIteratorIteratorU8.next iterator ⦃ (item : Option U8) (next : FormatABytes) =>
      item = (iteratorBytes iterator).head? ∧ tracks next ((iteratorBytes iterator).drop 1) ⦄ := by
  unfold FormatABytes.Insts.CoreIterTraitsIteratorIteratorU8.next
  cases length : iterator.length_byte with
  | some byte =>
    dsimp only
    have count : iterator.remaining.val = 1 + (unread iterator.current ++ normalizedPayload iterator.chunks.remaining.val).length := by
      simpa [iteratorBytes, length, Nat.add_comm] using tracked
    step
    simp [iteratorBytes, length, tracks, i_post, count]
  | none =>
    dsimp only
    apply spec_bind (slice_next_correct iterator.current)
    rintro ⟨item, current⟩ ⟨head, rest⟩
    cases item with
    | some byte =>
      have found : (unread iterator.current)[0]? = some byte := by
        simpa only [List.head?_eq_getElem?] using head.symm
      obtain ⟨_, first⟩ := emitted _ _ found
      have bytes : iteratorBytes iterator =
          byte :: unread current ++ normalizedPayload iterator.chunks.remaining.val := by
        rw [iteratorBytes, length, rest]
        simpa only [Option.toList_none, List.nil_append, List.cons_append] using
          congrArg (fun initial => initial ++ normalizedPayload iterator.chunks.remaining.val) first
      rw [bytes] at tracked ⊢
      step as ⟨remaining, count, _inBounds⟩
      simp [tracks, iteratorBytes, count, tracked]
    | none =>
      have empty : unread iterator.current = [] := List.head?_eq_none_iff.mp head.symm
      have exhausted : unread current = [] := by simp [rest, empty]
      apply spec_bind (next_chunk_correct iterator.chunks)
      rintro ⟨item, chunks⟩ outcome
      cases item with
      | none =>
        obtain ⟨before, after⟩ := outcome
        simp [iteratorBytes, length, empty, exhausted, before, after, normalizedPayload_empty, tracks, tracked, spec_ok]
      | some chunk =>
        obtain ⟨nonempty, payload⟩ := outcome
        simp [core.slice.Slice.iter]
        apply spec_bind (slice_next_correct ⟨chunk, 0⟩)
        rintro ⟨item, next⟩ ⟨head, tail⟩
        simp only [unread, List.drop_zero] at head tail
        cases item with
        | none => exact False.elim (nonempty (List.head?_eq_none_iff.mp head.symm))
        | some byte =>
          have found : chunk.val[0]? = some byte := by
            simpa only [List.head?_eq_getElem?] using head.symm
          obtain ⟨_, first⟩ := emitted _ _ found
          have bytes : iteratorBytes iterator =
              byte :: unread next ++ normalizedPayload chunks.remaining.val := by
            rw [iteratorBytes, length, empty, payload]
            have rest : unread next = chunk.val.drop 1 := tail
            rw [rest]
            simpa only [Option.toList_none, List.nil_append, List.cons_append] using
              congrArg (fun initial => initial ++ normalizedPayload chunks.remaining.val) first
          rw [bytes] at tracked ⊢
          step as ⟨remaining, count, _inBounds⟩
          simp [tracks, iteratorBytes, count, tracked]

def normalizedFrame (wire : List U8) : List U8 :=
  let header := (wire.drop 1).take 9
  let rest := normalizedPayload (wire.drop 12)
  U8.ofNatCore ((header.length + rest.length) % 256) (by apply Nat.mod_lt; decide) :: (header ++ rest)

theorem frame_bytes_correct (frame : FormatAFrame) (header : 12 ≤ frame.data.val.length)
    (size : frame.length.val + removedBytes (frame.data.val.drop 12) = frame.data.val.length - 2) :
    frame.bytes ⦃ iterator => tracks iterator (normalizedFrame frame.data.val) ⦄ := by
  have restSize := normalizedPayload_length (frame.data.val.drop 12)
  have prefixSize : ((frame.data.val.drop 1).take 9).length = 9 := by simp; omega
  have length : frame.length.val = 1 + (((frame.data.val.drop 1).take 9) ++ normalizedPayload (frame.data.val.drop 12)).length := by
    simp only [List.length_drop] at restSize
    simp only [List.length_append, prefixSize]
    omega
  unfold FormatAFrame.bytes
  step
  simp [lift]
  step
  simp [core.slice.Slice.iter]
  step
  have front : s.val = (frame.data.val.drop 1).take 9 := by simpa [List.slice] using s_post
  have back : s1.val = frame.data.val.drop 12 := by simpa using s1_post
  have encoded :
      UScalar.cast .U8 i =
        U8.ofNatCore ((((frame.data.val.drop 1).take 9).length + (normalizedPayload (frame.data.val.drop 12)).length) % 256)
          (by apply Nat.mod_lt; decide) := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, U8.ofNatCore_val_eq]
    congr 1
    simp only [List.length_append] at length
    omega
  simp [tracks, iteratorBytes, unread, normalizedFrame, front, back, encoded, length, Nat.add_comm]

theorem compatible_bytes (data : Slice U8) :
    FormatAFrame.new data ⦃ result =>
      match result with
      | none => headerValid data.val = false
      | some frame => frame.bytes ⦃ iterator => tracks iterator (normalizedFrame data.val) ⦄ ⦄ := by
  apply spec_mono (compatible_correct data)
  intro outcome matched
  cases outcome with
  | none => exact matched
  | some frame =>
    obtain ⟨valid, rfl, size⟩ := matched
    have header : 12 ≤ frame.data.val.length := by
      simpa [headerValid, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp valid).1
    exact frame_bytes_correct frame header size

theorem strict_bytes (data : Slice U8) (frame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some frame)) :
    frame.bytes ⦃ iterator => tracks iterator (normalizedFrame data.val) ⦄ := by
  have same := strict_success_preserves_view data frame accepted
  obtain ⟨_, rfl, bytes⟩ := spec_exists (spec_and same (compatible_bytes data))
  exact bytes

private theorem payload_head (wire : List U8) : (normalizedPayload wire).head? = wire.head? := by
  rw [normalizedPayload.eq_1 wire]
  by_cases empty : chunkLength wire = 0
  · simp [empty]
  · have positive : 0 < chunkLength wire := by omega
    have nonempty : wire ≠ [] := by
      have fits := chunkLength_fits wire empty
      intro bad
      simp [bad] at fits
    cases wire <;> simp_all

theorem normalized_ci_offset (wire : List U8) (header : 12 ≤ wire.length) :
    (normalizedFrame wire)[10]? = wire[12]? := by
  have size : ((wire.drop 1).take 9).length = 9 := by simp; omega
  change (((wire.drop 1).take 9) ++ normalizedPayload (wire.drop 12))[9]? = wire[12]?
  rw [List.getElem?_append_right (by omega), size]
  change (normalizedPayload (wire.drop 12))[0]? = wire[12]?
  rw [← List.head?_eq_getElem?, payload_head, List.head?_eq_getElem?, List.getElem?_drop]

private theorem strict_payload_offset (wire : List U8) (left index : Nat)
    (valid : payloadValid wire left = true) (inside : index < left) :
    (normalizedPayload wire)[index]? = wire[index + 2 * (index / 16)]? := by
  induction left using Nat.strongRecOn generalizing wire index with
  | ind left ih =>
    have positive : left ≠ 0 := by omega
    have chosen := payload_chunk_length wire left positive valid
    rw [payloadValid.eq_1] at valid
    simp only [positive, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨fits, _⟩, validTail⟩ := valid
    have nonzero : min left 16 ≠ 0 := by omega
    rw [normalizedPayload.eq_1 wire, chosen, ite_eq_right nonzero]
    have firstSize : (wire.take (min left 16)).length = min left 16 := by simp; omega
    by_cases first : index < min left 16
    · rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left first,
        Nat.div_eq_of_lt (by omega : index < 16)]
      rfl
    · have full : min left 16 = 16 := by omega
      rw [List.getElem?_append_right (by omega), firstSize]
      rw [full] at validTail ⊢
      rw [ih (left - 16) (by omega) _ (index - 16) validTail (by omega), List.getElem?_drop]
      congr 1
      omega

theorem strict_normalized_offset (wire : List U8) (index : Nat) (valid : wireValid wire = true)
    (inside : index < wire[0]!.val - 9) :
    (normalizedFrame wire)[10 + index]? = wire[12 + index + 2 * (index / 16)]? := by
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨present, _⟩, _⟩, blocks⟩ := valid
  have size : ((wire.drop 1).take 9).length = 9 := by simp; omega
  rw [show 10 + index = (9 + index) + 1 by omega, normalizedFrame, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega), size, show 9 + index - 9 = index by omega]
  rw [strict_payload_offset _ _ _ blocks (by omega), List.getElem?_drop]
  congr 1
  omega

#print axioms strict_normalized_offset

#print axioms iterator_next_correct
#print axioms compatible_bytes
#print axioms strict_bytes
#print axioms normalized_ci_offset

def readBytes : Nat → FormatABytes → Result (List U8 × FormatABytes)
  | 0, iterator => ok ([], iterator)
  | n + 1, iterator => do
    let (byte, next) ← FormatABytes.Insts.CoreIterTraitsIteratorIteratorU8.next iterator
    match byte with
    | none => ok ([], next)
    | some head =>
      let (tail, last) ← readBytes n next
      ok (head :: tail, last)

theorem read_prefix (count : Nat) (iterator : FormatABytes) (bytes : List U8)
    (tracked : tracks iterator bytes) :
    readBytes count iterator ⦃ fun (read, next) => read = bytes.take count ∧ tracks next (bytes.drop count) ⦄ := by
  induction count generalizing iterator bytes with
  | zero => simpa [readBytes, spec_ok] using tracked
  | succ n ih =>
    unfold readBytes
    apply spec_bind (iterator_next_correct iterator (tracked.1.symm ▸ tracked.2))
    rintro ⟨item, next⟩ ⟨head, tail⟩
    rw [tracked.1] at head tail
    cases bytes with
    | nil => simp_all [spec_ok]
    | cons byte rest =>
      simp at head tail
      subst item
      apply spec_bind (ih next rest tail)
      rintro ⟨read, last⟩ ⟨readEq, lastTracks⟩
      simp [readEq, lastTracks, spec_ok]

theorem size_hint_exact (iterator : FormatABytes) (bytes : List U8) (tracked : tracks iterator bytes) :
    FormatABytes.Insts.CoreIterTraitsIteratorIteratorU8.size_hint iterator ⦃ fun (low, high) =>
      low.val = bytes.length ∧ high.map UScalar.val = some bytes.length ⦄ := by
  simp [FormatABytes.Insts.CoreIterTraitsIteratorIteratorU8.size_hint, spec_ok, tracked.2]

theorem strict_read_prefix (data : Slice U8) (frame : FormatAFrame) (count : Nat)
    (accepted : FormatAFrame.new_strict data = ok (some frame)) :
    Std.bind frame.bytes (readBytes count) ⦃ fun (read, next) =>
      read = (normalizedFrame data.val).take count ∧ tracks next ((normalizedFrame data.val).drop count) ⦄ := by
  apply spec_bind (strict_bytes data frame accepted)
  intro iterator tracked
  exact read_prefix count iterator _ tracked

#print axioms read_prefix
#print axioms size_hint_exact
#print axioms strict_read_prefix

end OmsFormatA
