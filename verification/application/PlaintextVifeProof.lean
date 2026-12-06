import RecordSize

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace PlaintextVife

def asciiBytes (bytes : List U8) : Bool :=
  bytes.all (fun byte => decide (byte.val < 128))

def expected (bytes : List U8) : Except DataInformationError (List U8) :=
  match bytes with
  | [] => .error .DataTooShort
  | count :: tail =>
    if 9 < count.val then .error .InvalidValueInformation
    else if tail.length < count.val then .error .DataTooShort
    else if asciiBytes (tail.take count.val) then .ok (count :: tail.take count.val)
    else .error .InvalidValueInformation

def agrees (input : List U8) :
    core.result.Result PlainTextValueInformationExtension DataInformationError → Prop
  | .Err error => expected input = .error error
  | .Ok plaintext => expected input = .ok plaintext.val

private theorem ascii_loop_correct (remaining : List U8) (iter : core.slice.iter.Iter U8)
    (acc : Bool) (suffix : iter.slice.val.drop iter.i = remaining) :
    ascii_text_loop iter acc = ok (acc && asciiBytes remaining) := by
  induction remaining generalizing iter acc with
  | nil =>
    have exhausted : iter.slice.val.length ≤ iter.i := List.drop_eq_nil_iff.mp suffix
    unfold ascii_text_loop
    rw [loop.eq_1]
    simp [ascii_text_loop.body, core.slice.iter.IteratorSliceIter.next, Slice.len,
      Nat.not_lt_of_ge exhausted, asciiBytes]
  | cons byte tail ih =>
    have within : iter.i < iter.slice.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at suffix
    rw [List.drop_eq_getElem_cons within] at suffix
    obtain ⟨head, rest⟩ := List.cons.inj suffix
    unfold ascii_text_loop
    rw [loop.eq_1]
    have byteEq : iter.slice[iter.i] = byte := head
    have asciiRange : byte ≤ 127#u8 ↔ byte.val < 128 := by
      change byte.val ≤ 127 ↔ byte.val < 128
      omega
    have asciiEq : (decide (byte ≤ 127#u8) : Bool) = decide (byte.val < 128) := by
      simp [asciiRange]
    have withinSlice : iter.i < iter.slice.len.val := by simpa [Slice.len] using within
    have next : ascii_text_loop.body iter acc =
        ok (ControlFlow.cont ({ iter with i := iter.i + 1 }, acc && decide (byte.val < 128))) := by
      simp only [ascii_text_loop.body, core.slice.iter.IteratorSliceIter.next, withinSlice,
        dite_eq_left, bind_ok, core.num.U8.is_ascii]
      erw [byteEq]
      change ok (ControlFlow.cont ({ iter with i := iter.i + 1 }, acc && decide (byte ≤ 127#u8))) = _
      rw [asciiEq]
    simp only [next, bind_ok]
    change ascii_text_loop { iter with i := iter.i + 1 } (acc && decide (byte.val < 128)) = _
    simpa [asciiBytes, Bool.and_assoc] using
      ih { iter with i := iter.i + 1 } (acc && decide (byte.val < 128)) rest

theorem ascii_correct (data : Slice U8) : ascii_text data = ok (asciiBytes data.val) := by
  simpa [ascii_text, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
    ascii_loop_correct data.val ⟨data, 0⟩ true (by simp)

set_option maxHeartbeats 1500000 in
theorem new_correct (data : Slice U8) :
    PlainTextValueInformationExtension.new data ⦃ agrees data.val ⦄ := by
  unfold PlainTextValueInformationExtension.new
  cases bytes : data.val with
  | nil => simp [core.slice.Slice.is_empty, bytes, agrees, expected, spec_ok]
  | cons count tail =>
    simp [core.slice.Slice.is_empty, Slice.index_usize, bytes, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    by_cases tooLong : 9 < count.val
    · simp [tooLong, agrees, expected, spec_ok]
    · simp [tooLong]
      step
      have sizeValue : i1.val = count.val + 1 := by
        simpa [core.convert.num.FromUsizeU8.from_val_eq] using i1_post
      by_cases fits : count.val ≤ tail.length
      · have countBound : count.val ≤ 9 := Nat.le_of_not_gt tooLong
        cases clean : asciiBytes (tail.take count.val) <;>
          simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
            fits, bytes, sizeValue, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            ascii_correct, clean, agrees, expected, tooLong, spec_ok, List.slice]
      · have oversized : ¬ i1.val ≤ data.val.length := by simp [bytes]; omega
        simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
          oversized, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, agrees, expected, tooLong, Nat.lt_of_not_ge fits, spec_ok]

theorem success_fields (input : List U8) (plaintext : PlainTextValueInformationExtension)
    (parsed : agrees input (.Ok plaintext)) :
    ∃ (count : U8) (tail : List U8),
      input = count :: tail ∧ count.val ≤ 9 ∧ count.val ≤ tail.length ∧
      asciiBytes (tail.take count.val) = true ∧ plaintext.val = count :: tail.take count.val ∧
      plaintext.val.length = count.val + 1 := by
  cases input with
  | nil => simp [agrees, expected] at parsed
  | cons count tail =>
    by_cases tooLong : 9 < count.val
    · simp [agrees, expected, tooLong] at parsed
    by_cases truncated : tail.length < count.val
    · simp [agrees, expected, tooLong, truncated] at parsed
    cases encodedAscii : asciiBytes (tail.take count.val) with
    | false => simp [agrees, expected, tooLong, truncated, encodedAscii] at parsed
    | true =>
      have exactBytes : count :: tail.take count.val = plaintext.val := by
        simpa [agrees, expected, tooLong, truncated, encodedAscii] using parsed
      refine ⟨count, tail, rfl, Nat.le_of_not_gt tooLong, Nat.le_of_not_gt truncated,
        encodedAscii, exactBytes.symm, ?_⟩
      simp [← exactBytes, List.length_take, Nat.min_eq_left (Nat.le_of_not_gt truncated)]

#print axioms ascii_correct
#print axioms new_correct
#print axioms success_fields

end PlaintextVife
