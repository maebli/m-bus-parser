import ProductionUnsignedField
import IntegerWireMath

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open BinaryField

namespace ProductionUnsignedInteger

abbrev append := read_unsigned_integer.closure.Insts.CoreOpsFunctionFnMutPairU64Shared1U8U64

theorem append_exact (word : U64) (byte : U8) :
    append.call_mut () (word, byte) ⦃ result => result.1.bv = appendOctet byte word.bv ⦄ := by
  simp only [read_unsigned_integer.closure.Insts.CoreOpsFunctionFnMutPairU64Shared1U8U64.call_mut,
    read_unsigned_integer.closure.Insts.CoreOpsFunctionFnPairU64Shared1U8U64.call]
  step as ⟨value, _, bits⟩
  simp [appendOctet, lift, spec_ok, bits]

theorem truncation (payload : Slice U8) (width : Usize) (order : Bool)
    (short : payload.val.length < width.val) :
    read_unsigned_integer payload width order = ok (.Err .InsufficientData) := by
  simp [read_unsigned_integer, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    Nat.not_le_of_lt short, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem forward_scan (wire : List U8) (initial : U64) :
    TrustedRustStdModel.foldElements append wire initial () ⦃ result =>
      result.bv = wire.foldl (fun word byte => appendOctet byte word) initial.bv ⦄ := by
  induction wire generalizing initial with
  | nil => simp [TrustedRustStdModel.foldElements, spec_ok]
  | cons byte rest ih =>
    rw [TrustedRustStdModel.foldElements]
    apply spec_bind (append_exact initial byte)
    rintro ⟨next, ⟨⟩⟩ nextWord
    change next.bv = appendOctet byte initial.bv at nextWord
    simpa [nextWord] using ih next

#print axioms append_exact
#print axioms truncation
#print axioms forward_scan

private abbrev backward :=
  m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8

private def remaining (it : core.slice.iter.Iter U8) := (it.slice.val.drop it.i).reverse

private theorem next_back (it : core.slice.iter.Iter U8) :
    ∃ next, backward.next_back it = ok ((remaining it).head?, next) ∧
      remaining next = (remaining it).tail := by
  change ∃ next, core.slice.iter.IteratorSliceIter.next_back it = _ ∧ _
  unfold core.slice.iter.IteratorSliceIter.next_back
  split
  next valid =>
    refine ⟨⟨Slice.from (it.slice.val.take (it.slice.val.length - 1)) (by scalar_tac), it.i⟩, ?_, ?_⟩
    · simp [remaining, List.getLast?_eq_getElem?]
      have idx : it.i + (it.slice.val.length - it.i - 1) = it.slice.val.length - 1 := by omega
      rw [idx, List.getElem?_eq_getElem (by omega)]
      rfl
    · simp [remaining, List.drop_take, List.tail_reverse, List.dropLast_eq_take]
      omega
  next exhausted =>
    have empty : it.slice.val.drop it.i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt exhausted)
    refine ⟨it, ?_, ?_⟩ <;> simp [remaining, empty]

theorem reverse_scan (it : core.slice.iter.Iter U8) (initial : U64) :
    core.iter.traits.double_ended.DoubleEndedIterator.rfold.default backward append it initial () ⦃ result =>
      result.bv = (remaining it).foldl (fun word byte => appendOctet byte word) initial.bv ⦄ := by
  unfold core.iter.traits.double_ended.DoubleEndedIterator.rfold.default
    core.iter.traits.double_ended.DoubleEndedIterator.rfold.default_loop
  apply loop.spec_decr_nat (fun state => (remaining state.1).length)
    (fun (cursor, _, acc) => (remaining cursor).foldl (fun w b => appendOctet b w) acc.bv =
      (remaining it).foldl (fun w b => appendOctet b w) initial.bv)
  · rintro ⟨cursor, ⟨⟩, acc⟩ inv
    obtain ⟨next, transition, tail⟩ := next_back cursor
    change core.slice.iter.IteratorSliceIter.next_back cursor = ok ((remaining cursor).head?, next) at transition
    simp only [core.iter.traits.double_ended.DoubleEndedIterator.rfold.default_loop.body, transition, bind_ok]
    cases wire : remaining cursor with
    | nil => simpa [wire, spec_ok] using inv
    | cons byte rest =>
      simp only [List.head?_cons]
      apply spec_bind (append_exact acc byte)
      rintro ⟨newAcc, ⟨⟩⟩ bits
      change newAcc.bv = appendOctet byte acc.bv at bits
      simp only [wire, List.tail_cons] at tail
      simp only [wire, List.foldl_cons] at inv
      simp [spec_ok, bits, tail, inv]
  · rfl

private def checkedValue (width : Usize) (value : U64) :
    Result (core.result.Result U64 DataRecordError) := do
  let bits ← width * 8#usize
  let padding ← 64#usize - bits
  let mask ← core.num.U64.MAX >>> padding
  if value = mask then
    let error ← core.convert.IntoFrom.into DataRecordError.Insts.CoreConvertFromDataInformationError
      DataInformationError.InvalidValueInformation
    ok (.Err error)
  else ok (.Ok value)

private theorem checked_exact (width : Usize) (value : U64)
    (positive : 0 < width.val) (fits : width.val ≤ 8) :
    checkedValue width value = ok (if value.bv = (BitVec.allOnes 64) >>> (64 - width.val * 8)
      then .Err (.DataInformationError .InvalidValueInformation) else .Ok value) := by
  suffices law : checkedValue width value ⦃ r =>
      r = (if value.bv = (BitVec.allOnes 64) >>> (64 - width.val * 8)
        then .Err (.DataInformationError .InvalidValueInformation) else .Ok value) ⦄ by
    cases h : checkedValue width value with
    | ret v => simpa [h, spec_ok] using law
    | vis e k => simp [h] at law
    | div => simp [h] at law
  unfold checkedValue
  step as ⟨bits, bitsEq⟩
  step as ⟨padding, paddingEq, _⟩
  step as ⟨mask, _, maskBits⟩
  have literal : core.num.U64.MAX.bv = BitVec.allOnes 64 := by decide
  have maskEq : mask.bv = BitVec.allOnes 64 >>> (64 - width.val * 8) := by
    simpa only [literal, paddingEq, bitsEq] using maskBits
  have same : value = mask ↔ value.bv = BitVec.allOnes 64 >>> (64 - width.val * 8) := by
    rw [← maskEq]
    cases value; cases mask; simp
  by_cases equalMask : value = mask
  · rw [ite_eq_left equalMask, ite_eq_left (same.mp equalMask)]
    simp [DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok]
  · rw [ite_eq_right equalMask, ite_eq_right (mt same.mpr equalMask)]
    simp [spec_ok]

#print axioms reverse_scan

private def scan (bytes : Slice U8) (msbFirst : Bool) : Result U64 :=
  if msbFirst then do
    let it ← core.slice.Slice.iter bytes
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold append it 0#u64 ()
  else do
    let it ← core.slice.Slice.iter bytes
    core.iter.traits.double_ended.DoubleEndedIterator.rfold.default backward append it 0#u64 ()

private theorem scan_exact (bytes : Slice U8) (msbFirst : Bool) :
    scan bytes msbFirst ⦃ value => value.bv =
      (if msbFirst then bytes.val else bytes.val.reverse).foldl
        (fun word byte => appendOctet byte word) 0 ⦄ := by
  cases msbFirst
  · simpa [scan, core.slice.Slice.iter, remaining] using reverse_scan ⟨bytes, 0⟩ 0#u64
  · simpa [scan, core.slice.Slice.iter, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold,
      TrustedRustStdModel.sliceFold] using forward_scan bytes.val 0#u64

def agrees (payload : List U8) (width : Nat) (msbFirst : Bool) :
    core.result.Result U64 DataRecordError → Prop
  | .Err .InsufficientData => payload.length < width
  | .Err (.DataInformationError .InvalidValueInformation) =>
    width ≤ payload.length ∧ ∀ b ∈ payload.take width, b.val = 255
  | .Ok value => width ≤ payload.length ∧ (∃ b ∈ payload.take width, b.val ≠ 255) ∧
    value.val = magnitude (if msbFirst then (payload.take width).reverse else payload.take width)
  | _ => False

theorem read_exact (payload : Slice U8) (width : Usize) (msbFirst : Bool)
    (positive : 0 < width.val) (fits : width.val ≤ 8) :
    read_unsigned_integer payload width msbFirst ⦃ agrees payload.val width.val msbFirst ⦄ := by
  by_cases enough : width.val ≤ payload.val.length
  · let bytes : Slice U8 := .from (payload.val.take width.val) (by scalar_tac)
    have length : bytes.val.length = width.val := by simp [bytes, enough]
    have math := unsigned_wire bytes.val msbFirst (length ▸ positive) (length ▸ fits)
    unfold read_unsigned_integer
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, enough,
      ↓reduceIte, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    change (do let value ← scan bytes msbFirst; checkedValue width value) ⦃ _ ⦄
    apply spec_bind (scan_exact bytes msbFirst)
    intro value decoded
    rw [checked_exact width value positive fits]
    rw [← decoded, length] at math
    by_cases allOnes : ∀ b ∈ bytes.val, b.val = 255
    · rw [ite_eq_left (math.2.mpr allOnes), spec_ok]
      exact ⟨enough, by simpa [bytes] using allOnes⟩
    · rw [ite_eq_right (mt math.2.mp allOnes), spec_ok]
      exact ⟨enough, by simpa [bytes] using allOnes, by simpa [bytes] using math.1⟩
  · have short := Nat.lt_of_not_ge enough
    rw [truncation payload width msbFirst short]
    simpa [agrees, spec_ok] using short

#print axioms read_exact

end ProductionUnsignedInteger
