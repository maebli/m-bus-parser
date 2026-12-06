import ProductionWirelessStripProof
import RootWirelessOnWireCrc

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessChunk

abbrev Scan := core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive Usize)

def remaining (scan : Scan) : Nat :=
  if scan.iter.exhausted then 0 else scan.iter.end.val

noncomputable abbrev revNext :=
  core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    (m_bus_parser.core.ops.range.RangeInclusive.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
      core.iter.range.StepUsize)

theorem rev_step (scan : Scan) (start : scan.iter.start.val = 1) :
    revNext scan ⦃ (item : Option Usize) (after : Scan) =>
      after.iter.start.val = 1 ∧
      if remaining scan = 0 then item = none
      else (∃ width, item = some width ∧ width.val = remaining scan) ∧
        remaining after + 1 = remaining scan ⦄ := by
  unfold revNext core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  change (do
    let (item, state) ← core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back
      core.iter.range.StepUsize scan.iter
    ok (item, (⟨state⟩ : Scan))) ⦃ _ ⦄
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    core.ops.range.RangeInclusive.is_empty
  have less (a b : Usize) : core.iter.range.StepUsize.partialOrdInst.lt a b =
      ok (decide (a.val < b.val)) := rfl
  have le (a b : Usize) : core.iter.range.StepUsize.partialOrdInst.le a b =
      ok (decide (a.val ≤ b.val)) := rfl
  have copy (a : Usize) : core.iter.range.StepUsize.cloneInst.clone a = ok a := rfl
  cases exhausted : scan.iter.exhausted with
  | true =>
    simp [exhausted, start, remaining, spec_ok]
  | false =>
    by_cases empty : scan.iter.end.val = 0
    · simp [exhausted, le, start, empty, remaining, pure, spec_ok]
    · have live : 1 ≤ scan.iter.end.val := by omega
      by_cases multiple : 1 < scan.iter.end.val
      · have back : core.iter.range.StepUsize.backward_checked scan.iter.end 1#usize =
          ok (some (Usize.ofNatCore (scan.iter.end.val - 1) (by scalar_tac))) := by
          change core.iter.range.UScalarStep.backward_checked _ _ = _
          simp [core.iter.range.UScalarStep.backward_checked, live]
          exact UScalar.eq_of_val_eq (by simp)
        simp [exhausted, le, less, start, live, multiple, remaining, pure]
        change Std.bind (core.iter.range.StepUsize.backward_checked scan.iter.end 1#usize) _ ⦃ _ ⦄
        rw [back]
        simp [spec_ok, start, empty, Usize.ofNatCore, Nat.sub_add_cancel live]
      · have one : scan.iter.end.val = 1 := by omega
        simp [exhausted, le, less, start, one, copy, remaining, pure, spec_ok]

def candidate (bytes : List U8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if WirelessCrc.checksum (bytes.take (n + 1)) =
        BitVec.fromBEBytes [bytes[n + 1]!.bv, bytes[n + 2]!.bv] then n + 1
    else candidate bytes n

theorem candidate_le (bytes : List U8) (cap : Nat) : candidate bytes cap ≤ cap := by
  induction cap with
  | zero => rfl
  | succ cap induction =>
    rw [candidate]
    split <;> omega

def chunkAt (bytes : List U8) (length : Nat) : List U8 × List U8 :=
  if length = 0 then (bytes, []) else (bytes.take length, bytes.drop (length + 2))

noncomputable abbrev scanLoop :=
  FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next_loop

private theorem scan_exact (bytes : Slice U8) (scan : Scan)
    (start : scan.iter.start.val = 1) (fits : remaining scan + 2 ≤ bytes.val.length) :
    scanLoop scan bytes ⦃ (chunk : Slice U8) (tail : Slice U8) =>
      (chunk.val, tail.val) = chunkAt bytes.val (candidate bytes.val (remaining scan)) ⦄ := by
  unfold scanLoop FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next_loop
  apply loop.spec_decr_nat remaining (fun current =>
    current.iter.start.val = 1 ∧ remaining current + 2 ≤ bytes.val.length ∧
      candidate bytes.val (remaining current) = candidate bytes.val (remaining scan))
  · intro current ⟨starts, bounds, selected⟩
    unfold FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next_loop.body
    apply spec_bind (rev_step current starts)
    rintro ⟨item, after⟩ ⟨startsAfter, advance⟩
    by_cases exhausted : remaining current = 0
    · simp [exhausted] at advance
      subst item
      simp [chunkAt, ← selected, exhausted, candidate, spec_ok, lift, Std.Array.empty]
    · simp only [exhausted, ↓reduceIte] at advance
      obtain ⟨⟨width, rfl, widthEq⟩, decrease⟩ := advance
      have widthBound : width.val + 2 ≤ bytes.val.length := by omega
      have widthPositive : 0 < width.val := by omega
      step
      step
      step
      simp only [lift, bind_ok]
      step
      apply spec_bind (WirelessCrc.crc_correct s)
      intro checksum checksumEq
      have prefixBytes : s.val = bytes.val.take width.val := by simpa [List.slice] using s_post
      have cmp (left right : U16) : left = right ↔ left.bv = right.bv := by
        constructor
        · exact congrArg UScalar.bv
        · intro eq
          exact UScalar.eq_of_val_eq (congrArg BitVec.toNat eq)
      have matched :
          checksum = core.num.U16.from_be_bytes (Array.make 2#usize [r, i2]) ↔
            WirelessCrc.checksum (bytes.val.take width.val) =
              BitVec.fromBEBytes [bytes.val[width.val]!.bv, bytes.val[width.val + 1]!.bv] := by
        rw [cmp, checksumEq, prefixBytes]
        change _ = BitVec.fromBEBytes [r.bv, i2.bv] ↔ _
        have hi : r = bytes.val[width.val]! := by
          rw [r_post, getElem!_pos]
        have lo : i2 = bytes.val[width.val + 1]! := by
          rw [← i1_post, i2_post, getElem!_pos]
        rw [hi, lo]
      have candidateStep : candidate bytes.val (remaining current) =
          if checksum = core.num.U16.from_be_bytes (Array.make 2#usize [r, i2]) then width.val
          else candidate bytes.val (remaining after) := by
        conv_lhs => rw [← decrease, candidate]
        rw [decrease, ← widthEq, show remaining after + 2 = width.val + 1 by omega]
        simp only [← matched]
      rw [candidateStep] at selected
      split
      · rename_i matching
        have chosen : width.val = candidate bytes.val (remaining scan) := by simpa [matching] using selected
        step
        step
        simp [chunkAt, ← chosen, show width.val ≠ 0 by omega, prefixBytes, i4_post, s1_post]
      · rename_i different
        simp [spec_ok, different] at selected ⊢
        exact ⟨startsAfter, by omega, selected, by omega⟩
  · exact ⟨start, fits, rfl⟩

def width (bytes : List U8) : Nat := candidate bytes (min 16 (bytes.length - 2))

theorem width_fits (bytes : List U8) (positive : width bytes ≠ 0) :
    width bytes + 2 ≤ bytes.length := by
  have cap := candidate_le bytes (min 16 (bytes.length - 2))
  have inside := Nat.min_le_right 16 (bytes.length - 2)
  unfold width at positive ⊢
  omega

theorem next_exact (chunks : FormatAChunks) :
    FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next chunks
    ⦃ (item : Option (Slice U8)) (after : FormatAChunks) =>
      if chunks.remaining.val = [] then item = none ∧ after = chunks
      else ∃ chunk, item = some chunk ∧
        (chunk.val, after.remaining.val) = chunkAt chunks.remaining.val (width chunks.remaining.val) ⦄ := by
  unfold FormatAChunks.Insts.CoreIterTraitsIteratorIteratorSharedASliceU8.next
  by_cases empty : chunks.remaining.val = []
  · simp [core.slice.Slice.is_empty, empty, spec_ok]
  · have nonzero : chunks.remaining.length ≠ 0 := by
      change chunks.remaining.val.length ≠ 0
      simpa using empty
    simp only [core.slice.Slice.is_empty, nonzero, decide_false, bind_ok, Bool.false_eq_true,
      empty, ↓reduceIte]
    by_cases long : 3#usize ≤ chunks.remaining.len
    · simp only [long, ↓reduceIte]
      step
      simp only [lift, bind_ok, core.ops.range.RangeInclusive.new,
        core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
      have cap : (core.cmp.impls.OrdUsize.min 16#usize i2).val =
          min 16 (chunks.remaining.val.length - 2) := by
        simp [core.cmp.impls.OrdUsize.min, min_def, i2_post, Std.UScalar.lt_equiv]
        split <;> split <;> simp_all; omega
      let initial : Scan := ⟨⟨1#usize, core.cmp.impls.OrdUsize.min 16#usize i2, false⟩⟩
      refine spec_bind (scan_exact chunks.remaining initial rfl ?_) ?_
      · change (core.cmp.impls.OrdUsize.min 16#usize i2).val + 2 ≤ chunks.remaining.val.length
        rw [cap]
        have inside := Nat.min_le_right 16 (chunks.remaining.val.length - 2)
        scalar_tac
      · rintro ⟨chunk, tail⟩ agreement
        refine (spec_ok _).mpr ⟨chunk, rfl, ?_⟩
        simpa [remaining, initial, cap, width] using agreement
    · have cap : chunks.remaining.val.length - 2 = 0 := by scalar_tac
      simp [long, spec_ok, lift, width, cap, candidate, chunkAt, Std.Array.empty]

def payload (bytes : List U8) : List U8 :=
  let n := width bytes
  if n = 0 then bytes else bytes.take n ++ payload (bytes.drop (n + 2))
termination_by bytes.length
decreasing_by
  have := width_fits bytes ‹width bytes ≠ 0›
  simp only [List.length_drop]
  omega

theorem payload_empty : payload [] = [] := by
  rw [payload.eq_1]
  simp [width, candidate]

theorem payload_bounded (bytes : List U8) : (payload bytes).length ≤ bytes.length := by
  rw [payload.eq_1 bytes]
  by_cases none : width bytes = 0
  · simp [none]
  · have fit := width_fits bytes none
    have tail := payload_bounded (bytes.drop (width bytes + 2))
    simp only [none, ↓reduceIte, List.length_append, List.length_take, List.length_drop] at *
    omega
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem chunk_law : ProductionWirelessStrip.ChunkLaw payload := by
  intro chunks
  apply spec_mono (next_exact chunks)
  rintro ⟨item, after⟩ agreement
  by_cases empty : chunks.remaining.val = []
  · simp only [empty, ↓reduceIte] at agreement
    obtain ⟨rfl, rfl⟩ := agreement
    simp [ProductionWirelessStrip.chunkAgrees, empty]
  · simp only [WP.uncurry', empty, ↓reduceIte] at agreement
    obtain ⟨chunk, rfl, result⟩ := agreement
    have first := congrArg Prod.fst result
    have second := congrArg Prod.snd result
    by_cases whole : width chunks.remaining.val = 0
    · simp [chunkAt, whole] at first second
      simp [ProductionWirelessStrip.chunkAgrees, first, second, payload.eq_1 chunks.remaining.val,
        whole, payload_empty, empty]
    · have fits := width_fits chunks.remaining.val whole
      simp [chunkAt, whole] at first second
      change chunk.val ≠ [] ∧ payload chunks.remaining.val = chunk.val ++ payload after.remaining.val
      constructor
      · intro nil
        have size := congrArg List.length (nil.symm.trans first)
        simp only [List.length_nil, List.length_take, Nat.min_eq_left (by omega : width chunks.remaining.val ≤ chunks.remaining.val.length)] at size
        omega
      · rw [first, second, payload.eq_1 chunks.remaining.val]
        simp [whole]

#print axioms rev_step
#print axioms scan_exact
#print axioms next_exact
#print axioms chunk_law

end ProductionWirelessChunk
