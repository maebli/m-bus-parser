import StrictFrameProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

def headerValid (wire : List U8) : Bool :=
  decide (12 ≤ wire.length) && blockValid (wire.take 12)

theorem header_correct (data : Slice U8) :
    valid_format_a_header data ⦃ outcome => outcome = headerValid data.val ⦄ := by
  unfold valid_format_a_header
  dsimp only
  split
  · have long : 12 ≤ data.val.length := by scalar_tac
    step
    have taken : s.val = data.val.take 12 := by simpa [List.slice] using s_post
    simpa [headerValid, long, taken] using block_correct s
  · simp [spec_ok, headerValid, show ¬12 ≤ data.val.length by scalar_tac]

def candidate (wire : List U8) : Nat → Nat
  | 0 => 0
  | n + 1 => if blockValid (wire.take (n + 1 + 2)) then n + 1 else candidate wire n

theorem candidate_le (wire : List U8) (cap : Nat) :
    candidate wire cap ≤ cap := by
  induction cap with
  | zero => rfl
  | succ cap ih => simp only [candidate]; split <;> omega

private theorem candidate_loop_correct (data : Slice U8) (cap : Usize)
    (fits : cap.val + 2 ≤ data.val.length) :
    format_a_chunk_length_loop data cap ⦃ value => value.val = candidate data.val cap.val ⦄ := by
  unfold format_a_chunk_length_loop
  apply loop.spec_decr_nat (fun c => c.val)
    (fun c => c.val + 2 ≤ data.val.length ∧ candidate data.val c.val = candidate data.val cap.val)
  · intro c ⟨inside, invariant⟩
    unfold format_a_chunk_length_loop.body
    by_cases empty : c.val = 0
    · have done : ¬0#usize < c := by scalar_tac
      simp [done, spec_ok, ← invariant, empty, candidate]
    · have more : 0#usize < c := by scalar_tac
      simp [more]
      step
      step
      step
      have taken : s.val = data.val.take (c.val + 2) := by
        simpa [List.slice, i_post] using s_post
      have succ : c.val = (c.val - 1) + 1 := by omega
      have current : candidate data.val c.val =
          if b then c.val else candidate data.val (c.val - 1) := by
        conv_lhs => rw [succ, candidate]
        rw [← succ, ← taken, ← b_post]
      rw [current] at invariant
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step
        refine ⟨by omega, ?_, by omega⟩
        simpa only [length1_post, Bool.false_eq_true, ↓reduceIte] using invariant
      | true => simpa [spec_ok] using invariant
  · exact ⟨fits, rfl⟩

def chunkLength (wire : List U8) : Nat :=
  candidate wire (min 16 (wire.length - 2))

@[step] theorem chunk_correct (data : Slice U8) :
    format_a_chunk_length data ⦃ value => value.val = chunkLength data.val ⦄ := by
  unfold format_a_chunk_length
  dsimp only
  split
  · simp [spec_ok, chunkLength, candidate, show data.val.length - 2 = 0 by scalar_tac]
  · step
    simp [lift]
    have cap : (core.cmp.impls.OrdUsize.min 16#usize i2).val = min 16 (data.val.length - 2) := by
      simp [core.cmp.impls.OrdUsize.min, min_def, i2_post, Std.UScalar.lt_equiv]
      split <;> split <;> simp_all; omega
    unfold chunkLength
    rw [← cap]
    apply candidate_loop_correct
    rw [cap]
    have minBound : min 16 (data.val.length - 2) ≤ data.val.length - 2 := Nat.min_le_right _ _
    scalar_tac


theorem chunkLength_fits (wire : List U8) (nonzero : chunkLength wire ≠ 0) :
    chunkLength wire + 2 ≤ wire.length := by
  have bounded := candidate_le wire (min 16 (wire.length - 2))
  have within := Nat.min_le_right 16 (wire.length - 2)
  dsimp only [chunkLength] at nonzero ⊢
  omega

def removedBytes (wire : List U8) : Nat :=
  let length := chunkLength wire
  if length = 0 then 0 else 2 + removedBytes (wire.drop (length + 2))
termination_by wire.length
decreasing_by
  have fits := chunkLength_fits wire ‹chunkLength wire ≠ 0›
  simp only [List.length_drop]
  omega

private theorem normalized_length_correct (data : Slice U8) (length : Usize)
    (inside : data.val.length ≤ length.val) :
    FormatAFrame.new_loop data length ⦃ value => value.val + removedBytes data.val = length.val ⦄ := by
  unfold FormatAFrame.new_loop
  apply loop.spec_decr_nat (fun (remaining, _) => remaining.val.length)
    (fun (remaining, current) => remaining.val.length ≤ current.val ∧
      current.val + removedBytes data.val = length.val + removedBytes remaining.val)
  · rintro ⟨remaining, current⟩ ⟨fits, invariant⟩
    dsimp only at fits invariant ⊢
    unfold FormatAFrame.new_loop.body
    step
    have zero : payload_length = 0#usize ↔ chunkLength remaining.val = 0 := by
      rw [UScalar.eq_equiv, payload_length_post]
      rfl
    rw [removedBytes.eq_1 remaining.val] at invariant
    by_cases empty : chunkLength remaining.val = 0
    · simpa [zero, empty, spec_ok] using invariant
    · have chunkFits := chunkLength_fits remaining.val empty
      simp [zero, empty]
      step
      step
      step
      have rest : remaining1.val = remaining.val.drop (chunkLength remaining.val + 2) := by
        simpa [i_post, payload_length_post] using remaining1_post
      simp only [empty, ↓reduceIte, ← rest] at invariant
      have restSize : remaining1.val.length =
          remaining.val.length - (chunkLength remaining.val + 2) := by simp [rest]
      refine ⟨by omega, by omega, by omega⟩
  · exact ⟨inside, rfl⟩

def compatibleAgrees (data : Slice U8) : Option FormatAFrame → Prop
  | none => headerValid data.val = false
  | some frame =>
    headerValid data.val = true ∧ frame.data = data ∧
      frame.length.val + removedBytes (data.val.drop 12) = data.val.length - 2

theorem compatible_correct (data : Slice U8) :
    FormatAFrame.new data ⦃ compatibleAgrees data ⦄ := by
  unfold FormatAFrame.new
  apply spec_bind (header_correct data)
  intro header valid
  cases header with
  | false => simp [spec_ok, compatibleAgrees, ← valid]
  | true =>
    have accepted : headerValid data.val = true := valid.symm
    have long : 12 ≤ data.val.length := by
      simpa [headerValid, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp accepted).1
    simp
    step
    step
    have rest : remaining.val = data.val.drop 12 := by simpa using remaining_post
    apply spec_bind (normalized_length_correct remaining length (by simp [rest, length_post]; omega))
    intro value correct
    simpa [compatibleAgrees, spec_ok, accepted, rest, length_post] using correct

#print axioms compatible_correct

theorem payload_chunk_length (wire : List U8) (left : Nat) (nonzero : left ≠ 0)
    (valid : payloadValid wire left = true) :
    chunkLength wire = min left 16 := by
  rw [payloadValid.eq_1] at valid
  simp only [nonzero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨fits, block⟩, validTail⟩ := valid
  let count := min left 16
  have positive : 0 < count := by dsimp [count]; omega
  have small : count ≤ left := Nat.min_le_left _ _
  have chosen : min 16 (wire.length - 2) = count := by
    by_cases full : 16 ≤ left
    · dsimp [count] at *
      omega
    · have last : left - min left 16 = 0 := by omega
      rw [last, payloadValid] at validTail
      simp at validTail
      dsimp [count]
      omega
  have chunk : chunkLength wire = count := by
    unfold chunkLength
    rw [chosen]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    change blockValid (wire.take (count + 2)) = true at block
    rw [hn] at block ⊢
    simp [candidate, block]
  exact chunk

theorem payload_accounting (left : Nat) (wire : List U8)
    (valid : payloadValid wire left = true) : left + removedBytes wire = wire.length := by
  induction left using Nat.strong_induction_on generalizing wire with
  | ind left ih =>
    have original := valid
    rw [payloadValid] at valid
    by_cases empty : left = 0
    · subst left
      simp at valid
      subst wire
      simp [removedBytes, chunkLength, candidate]
    · simp only [empty, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨fits, _⟩, validTail⟩ := valid
      let count := min left 16
      have positive : 0 < count := by dsimp [count]; omega
      have small : count ≤ left := Nat.min_le_left _ _
      have chunk : chunkLength wire = count := payload_chunk_length wire left empty original
      have tail := ih (left - count) (by omega) (wire.drop (count + 2)) validTail
      rw [removedBytes, chunk]
      simp only [Nat.ne_of_gt positive, ↓reduceIte, List.length_drop] at *
      omega

theorem strict_success_preserves_view (data : Slice U8) (strictFrame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some strictFrame)) :
    FormatAFrame.new data ⦃ result => result = some strictFrame ⦄ := by
  have strict := strict_correct data
  rw [accepted, spec_ok] at strict
  obtain ⟨valid, sameData, declared⟩ := strict
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨headerFits, declaredFits⟩, crc⟩, payload⟩ := valid
  have header : headerValid data.val = true := by simp [headerValid, headerFits, crc]
  have counts := payload_accounting _ _ payload
  apply spec_mono (compatible_correct data)
  intro result compatible
  cases result with
  | none => simp [compatibleAgrees, header] at compatible
  | some frame =>
    obtain ⟨_, original, normalized⟩ := compatible
    have length : frame.length = strictFrame.length := by
      apply UScalar.eq_of_val_eq
      simp only [List.length_drop] at counts
      omega
    cases frame
    cases strictFrame
    simp_all

#print axioms strict_success_preserves_view

end OmsFormatA
