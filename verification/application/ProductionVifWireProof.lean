import ProductionPrimaryVif
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information

noncomputable section
namespace ProductionVifWire

abbrev rawVif :=
  ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from

def SliceFirst : Prop :=
  ∀ input : Slice U8, core.slice.Slice.first input = ok input.val.head?

theorem extension_flag (byte : U8) :
    ValueInformationField.has_extension ⟨byte⟩ = ok (decide (128 ≤ byte.val)) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> simp only [ValueInformationField.has_extension, lift, bind_ok] <;> rfl

theorem plaintext_flag (byte : U8) :
    ValueInformationField.value_information_contains_ascii ⟨byte⟩ =
      ok (decide (byte.val % 128 = 124)) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

theorem single_byte_block (first : SliceFirst) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (low : byte.val < 128)
    (noPlaintext : byte.val % 128 ≠ 124) :
    rawVif input = ok (.Ok ⟨⟨byte⟩, none, none⟩) := by
  have noExtension : ¬128 ≤ byte.val := by omega
  simp [rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    first input, wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    ValueInformationField.Insts.CoreConvertFromU8.from, extension_flag, plaintext_flag,
    noExtension, noPlaintext]

def findTerminator (bytes : List U8) : Option Nat :=
  (bytes.take 11).findIdx? fun byte => decide (byte.val < 128)

def StandardScan : Prop :=
  ∀ data : Slice U8, ∃ cursor taken found remaining,
    core.slice.Slice.iter data = ok cursor ∧
    core.iter.traits.iterator.Iterator.take.trait_default
      (core.iter.traits.iterator.IteratorSliceIter U8) cursor 11#usize = ok taken ∧
    core.iter.traits.iterator.Iterator.position.default
      (core.iter.traits.iterator.IteratorTake
        (core.iter.traits.iterator.IteratorSliceIter U8))
      ValueInformationFieldExtensions.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
      taken () = ok (found, remaining) ∧
    found.map (fun index => index.val) = findTerminator data.val

def extensionSpan (bytes : List U8) : Except DataInformationError (List U8) :=
  match findTerminator bytes with
  | none => .error (if bytes.length > 10 then .InvalidValueInformation else .DataTooShort)
  | some last =>
    if last < 10 then .ok (bytes.take (last + 1)) else .error .InvalidValueInformation

def extensionBytes : core.result.Result ValueInformationFieldExtensions DataInformationError →
    Except DataInformationError (List U8)
  | .Ok decoded => .ok decoded.val
  | .Err error => .error error

theorem extension_span (scan : StandardScan) (data : Slice U8) :
    ValueInformationFieldExtensions.new data ⦃ result =>
      extensionBytes result = extensionSpan data.val ⦄ := by
  obtain ⟨cursor, taken, found, remaining, iter, take, position, count⟩ := scan data
  have limit : MAX_VIFE_RECORDS + 1#usize = ok 11#usize := by
    rw [MAX_VIFE_RECORDS]
    change UScalar.add 10#usize 1#usize = _
    change UScalar.tryMk .Usize 11 = _
    have fits : UScalar.inBounds .Usize 11 := by simp [UScalar.inBounds]; scalar_tac
    have success := UScalar.tryMk_eq .Usize 11
    cases returned : UScalar.tryMk .Usize 11 with
    | ret result =>
      rw [returned] at success
      have value : result.val = 11 := success.1
      congr
      scalar_tac
    | vis effect continuation =>
      cases effect
      rw [returned] at success
      exact False.elim (success fits)
    | div => simp [returned] at success
  simp only [ValueInformationFieldExtensions.new, iter, limit, take, position, bind_ok]
  rw [extensionSpan, ← count]
  cases found with
  | none =>
    by_cases wide : 10 < data.val.length <;>
      simp [Slice.len, MAX_VIFE_RECORDS, wide, extensionBytes, spec_ok]
  | some last =>
    have located : findTerminator data.val = some last.val := count.symm
    have before := (List.findIdx?_eq_some_iff_getElem.mp located).1
    simp only [List.length_take] at before
    have safe : last.val + (1#usize).val ≤ UScalar.max .Usize := by
      have lower : 11 ≤ Usize.max := by scalar_tac
      rw [UScalar.max_USize_eq]
      change last.val + 1 ≤ _
      omega
    apply spec_bind (UScalar.add_spec safe)
    intro length bounded
    change length.val = last.val + 1 at bounded
    by_cases wide : 10 < length.val
    · have outside : ¬last.val < 10 := by omega
      simp [MAX_VIFE_RECORDS, wide, outside, extensionBytes, spec_ok]
    · have inside : last.val < 10 := by omega
      have present : last.val < data.val.length := by omega
      have inLimit : ¬10 ≤ last.val := by omega
      simp [MAX_VIFE_RECORDS, inside, inLimit, present, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeToUsizeSlice.get, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, extensionBytes, bounded, spec_ok]

theorem unterminated_extensions (scan : StandardScan) (data : Slice U8)
    (continued : ∀ byte ∈ data.val.take 11, 128 ≤ byte.val) :
    ValueInformationFieldExtensions.new data ⦃ result =>
      extensionBytes result =
        .error (if data.val.length > 10 then .InvalidValueInformation else .DataTooShort) ⦄ := by
  have missing : findTerminator data.val = none :=
    List.findIdx?_eq_none_iff.mpr fun byte member => by
      have := continued byte member
      simp
      omega
  simpa only [extensionSpan, missing] using extension_span scan data

theorem terminated_extensions (scan : StandardScan) (data : Slice U8) (last : Nat)
    (found : findTerminator data.val = some last) :
    ValueInformationFieldExtensions.new data ⦃ result =>
      extensionBytes result =
        if last < 10 then .ok (data.val.take (last + 1)) else .error .InvalidValueInformation ⦄ := by
  simpa only [extensionSpan, found] using extension_span scan data

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def ExactSizeLen : Prop := by
  first
  | exact ∀ extensions : ValueInformationFieldExtensions,
      core.iter.traits.exact_size.ExactSizeIterator.len.default
        ValueInformationFieldExtensions.Insts.CoreIterTraitsExact_sizeExactSizeIteratorValueInformationFieldExtension
        extensions = ok (Slice.len extensions)
  | exact True

private theorem extension_span_length {wire span : List U8} (found : extensionSpan wire = .ok span) :
    span.length ≤ 10 ∧ span.length ≤ wire.length := by
  unfold extensionSpan at found
  split at found
  · split at found <;> contradiction
  · rename_i last _
    split at found
    · simp only [Except.ok.injEq] at found
      rw [← found, List.length_take]
      omega
    · contradiction

def extensionBlock (byte : U8) : core.result.Result ValueInformationBlock DataInformationError →
    Except DataInformationError (List U8) → Prop
  | .Err error, .error expected => error = expected
  | .Ok block, .ok bytes =>
    block.value_information.data = byte ∧
      block.value_information_extension.map (fun extension => extension.val) = some bytes ∧
      block.plaintext_vife = none
  | _, _ => False

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem binary_extensions (firstByte : SliceFirst) (scan : StandardScan) (_len : ExactSizeLen)
    (data : Slice U8) (byte : U8) (tail : List U8) (wire : data.val = byte :: tail)
    (high : 128 ≤ byte.val) (binary : byte.val % 128 ≠ 124) :
    rawVif data ⦃ result => extensionBlock byte result (extensionSpan tail) ⦄ := by
  let suffix := data.drop 1#usize
  have bytes : suffix.val = tail := by simp [suffix, wire]
  have nonempty : 1 ≤ data.val.length := by simp [wire]
  have subrange : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      data { start := 1#usize } = ok (some suffix) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, nonempty, suffix]
  simp only [rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    firstByte data, wire, List.head?_cons, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ValueInformationField.Insts.CoreConvertFromU8.from,
    extension_flag, plaintext_flag, high, binary, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false, subrange]
  apply spec_bind (extension_span scan suffix)
  intro decoded outcome
  rw [bytes] at outcome
  cases expected : extensionSpan tail with
  | error error =>
    cases decoded with
    | Ok extensions => simp [extensionBytes, expected] at outcome
    | Err actual =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch,
        extensionBlock, extensionBytes, expected, spec_ok] using outcome
  | ok span =>
    cases decoded with
    | Err error => simp [extensionBytes, expected] at outcome
    | Ok extensions =>
      have exact : extensions.val = span := by simpa [extensionBytes, expected] using outcome
      first
      | simpa [extensionBlock, spec_ok] using exact
      | simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [_len extensions, bind_ok]
        have boundedSpan := (extension_span_length expected).1
        have safe : (1#usize).val + (Slice.len extensions).val ≤ UScalar.max .Usize := by
          simp only [Slice.len, exact]
          scalar_tac
        apply spec_bind (UScalar.add_spec safe)
        intro _ _
        simpa only [spec_ok, extensionBlock, Option.map_some, Option.some.injEq, true_and, and_true] using exact

def AsciiLaw : Prop :=
  ∀ input : Slice U8, core.slice.ascii.SliceU8.is_ascii input =
    ok (input.val.all fun byte => decide (byte.val < 128))

def plaintextSpan (bytes : List U8) : Except DataInformationError (List U8) :=
  match bytes with
  | [] => .error .DataTooShort
  | length :: tail =>
    if length.val > 9 then .error .InvalidValueInformation
    else if length.val > tail.length then .error .DataTooShort
    else if (tail.take length.val).all (fun byte => decide (byte.val < 128)) then
      .ok (length :: tail.take length.val)
    else .error .InvalidValueInformation

theorem plaintext_span (first : SliceFirst) (ascii : AsciiLaw) (data : Slice U8) :
    PlainTextValueInformationExtension.new data ⦃ result =>
      extensionBytes result = plaintextSpan data.val ⦄ := by
  unfold PlainTextValueInformationExtension.new
  rw [first data]
  cases wire : data.val with
  | nil =>
    simp [plaintextSpan, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, extensionBytes, spec_ok]
  | cons length tail =>
    simp only [List.head?_cons, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, lift]
    have cast : (core.convert.num.FromUsizeU8.from length).val = length.val := by scalar_tac
    by_cases long : 9 < length.val
    · simp [cast, long, plaintextSpan, extensionBytes, spec_ok]
    · have bound : (core.convert.num.FromUsizeU8.from length).val + (1#usize).val ≤ Usize.max := by
        have minimum : 10 ≤ Usize.max := by scalar_tac
        have one : (1#usize).val = 1 := rfl
        omega
      have short : ¬core.convert.num.FromUsizeU8.from length > 9#usize := by scalar_tac
      rw [ite_eq_right short]
      apply spec_bind (UScalar.add_spec (by simpa only [UScalar.max_USize_eq] using bound))
      intro span exactSpan
      have width : span.val = length.val + 1 := by simpa [cast] using exactSpan
      by_cases available : length.val ≤ tail.length
      · have enough : ¬tail.length < length.val := by omega
        simp [plaintextSpan, long, enough, core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get, available, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, width, wire]
        rw [ascii _]
        simp only [bind_ok, Slice.getElem!_val_drop]
        split <;> simp_all [extensionBytes, spec_ok]
      · have missing : ¬span.val ≤ data.val.length := by simpa [wire, width] using available
        simp [plaintextSpan, long, available, core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get, missing,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, extensionBytes, spec_ok]

def plaintextBlock : core.result.Result ValueInformationBlock DataInformationError →
    Except DataInformationError (List U8) → Prop
  | .Err error, .error expected => error = expected
  | .Ok block, .ok bytes =>
    block.value_information.data = 124#u8 ∧ block.value_information_extension = none ∧
      block.plaintext_vife.map (fun span => span.val) = some bytes
  | _, _ => False

private theorem plaintext_span_length {wire span : List U8} (found : plaintextSpan wire = .ok span) :
    ∃ length : U8, span.head? = some length ∧ length.val ≤ 9 ∧
      span.length = length.val + 1 ∧ span.length ≤ wire.length := by
  cases wire with
  | nil => simp [plaintextSpan] at found
  | cons length tail =>
    simp only [plaintextSpan] at found
    split at found
    · contradiction
    split at found
    · contradiction
    rename_i enough
    split at found
    · simp only [Except.ok.injEq] at found
      have available : length.val ≤ tail.length := by omega
      rw [← found]
      refine ⟨length, rfl, by omega, ?_, ?_⟩
      · simp [available]
      · simp [available]
    · contradiction

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem plaintext_only (firstByte : SliceFirst) (ascii : AsciiLaw)
    (data : Slice U8) (tail : List U8) (wire : data.val = 124#u8 :: tail) :
    rawVif data ⦃ result => plaintextBlock result (plaintextSpan tail) ⦄ := by
  let suffix := data.drop 1#usize
  have bytes : suffix.val = tail := by simp [suffix, wire]
  have nonempty : 1 ≤ data.val.length := by simp [wire]
  have subrange : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      data { start := 1#usize } = ok (some suffix) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, nonempty, suffix]
  simp only [rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    firstByte data, wire, List.head?_cons, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ValueInformationField.Insts.CoreConvertFromU8.from,
    extension_flag, plaintext_flag, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false, subrange]
  have noExt : decide (128 ≤ (124#u8).val) = false := rfl
  have asciiVif : decide ((124#u8).val % 128 = 124) = true := rfl
  simp only [noExt, asciiVif, Bool.false_eq_true, ite_true, ite_false, bind_ok, subrange,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (plaintext_span firstByte ascii suffix)
  intro decoded outcome
  rw [bytes] at outcome
  cases expected : plaintextSpan tail with
  | error error =>
    cases decoded with
    | Ok text => simp [extensionBytes, expected] at outcome
    | Err actual =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch,
        plaintextBlock, extensionBytes, expected, spec_ok] using outcome
  | ok span =>
    cases decoded with
    | Err error => simp [extensionBytes, expected] at outcome
    | Ok text =>
      have exact : text.val = span := by simpa [extensionBytes, expected] using outcome
      first
      | simpa [plaintextBlock, spec_ok] using exact
      | obtain ⟨length, head, short, _, _⟩ := plaintext_span_length expected
        have header := firstByte text
        rw [exact, head] at header
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        simp only [PlainTextValueInformationExtension.ascii_len, header, bind_ok]
        have cast : (UScalar.cast .Usize length).val = length.val := by scalar_tac
        have safe : (UScalar.cast .Usize length).val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
        apply spec_bind (UScalar.add_spec safe)
        intro width decodedWidth
        have offsetSafe : (1#usize).val + width.val ≤ UScalar.max .Usize := by scalar_tac
        apply spec_bind (UScalar.add_spec offsetSafe)
        intro _ _
        simp [extension_flag, noExt, plaintextBlock, exact, spec_ok]

def plaintextFirst : Bool := false

def mixedSpan (tail : List U8) : Except DataInformationError (List U8 × List U8) :=
  if plaintextFirst then
    match plaintextSpan tail with
    | .error error => .error error
    | .ok text =>
      match extensionSpan (tail.drop text.length) with
      | .error error => .error error
      | .ok extensions => .ok (extensions, text)
  else
    match extensionSpan tail with
    | .error error => .error error
    | .ok extensions =>
      match plaintextSpan (tail.drop extensions.length) with
      | .error error => .error error
      | .ok text => .ok (extensions, text)

def mixedBlock (result : core.result.Result ValueInformationBlock DataInformationError)
    (expected : Except DataInformationError (List U8 × List U8)) : Prop :=
  match result, expected with
  | .Err actual, .error error => actual = error
  | .Ok block, .ok (extensions, text) =>
    block.value_information.data = 252#u8 ∧
      block.value_information_extension.map (fun span => span.val) = some extensions ∧
      block.plaintext_vife.map (fun span => span.val) = some text
  | _, _ => False

private theorem as_return {α : Type} {act : Result α} {post : α → Prop}
    (concludes : act ⦃ post ⦄) : ∃ value, act = ok value ∧ post value := by
  cases act with
  | ret value => exact ⟨value, rfl, (spec_ok value).mp concludes⟩
  | vis effect continuation => simp at concludes
  | div => simp at concludes

private theorem suffix_get (data : Slice U8) (offset : Usize) (available : offset.val ≤ data.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
      { start := offset } = ok (some (data.drop offset)) := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, available]

private theorem suffix_bytes (data : Slice U8) (offset : Usize) (tail : List U8) (byte : U8)
    (wire : data.val = byte :: tail) (index : Nat) (exactOffset : offset.val = index + 1) :
    (data.drop offset).val = tail.drop index := by
  simp [wire, exactOffset]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem both_extensions (firstByte : SliceFirst) (scan : StandardScan) (ascii : AsciiLaw)
    (_len : ExactSizeLen) (data : Slice U8) (tail : List U8)
    (wire : data.val = 252#u8 :: tail) :
    rawVif data ⦃ result => mixedBlock result (mixedSpan tail) ⦄ := by
  let suffix := data.drop 1#usize
  have bytes : suffix.val = tail := by simp [suffix, wire]
  have nonempty : 1 ≤ data.val.length := by simp [wire]
  have subrange := suffix_get data 1#usize nonempty
  have high : decide (128 ≤ (252#u8).val) = true := rfl
  have textFlag : decide ((252#u8).val % 128 = 124) = true := rfl
  simp only [rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    firstByte data, wire, List.head?_cons, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ValueInformationField.Insts.CoreConvertFromU8.from,
    extension_flag, plaintext_flag, high, textFlag, ite_true, subrange, mixedSpan, plaintextFirst,
    Bool.false_eq_true, ite_false]
  first
  | refine spec_bind (extension_span scan suffix) ?_
    intro result checked
    rw [bytes] at checked
    cases result with
    | Err error =>
      have wanted : extensionSpan tail = .error error := checked.symm
      simp [wanted, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]
    | Ok extensions =>
      have wanted : extensionSpan tail = .ok extensions.val := checked.symm
      have ⟨narrow, available⟩ := extension_span_length wanted
      simp only [wanted, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [_len extensions, bind_ok]
      have safe : (1#usize).val + (Slice.len extensions).val ≤ UScalar.max .Usize := by
        simp only [Slice.len]
        scalar_tac
      refine spec_bind (UScalar.add_spec safe) ?_
      intro offset computed
      have exactOffset : offset.val = extensions.val.length + 1 := by
        simp only [Slice.len] at computed
        scalar_tac
      have inBounds : offset.val ≤ data.val.length := by simp [exactOffset, wire, available]
      have textWire := suffix_bytes data offset tail 252#u8 wire _ exactOffset
      simp only [suffix_get data offset inBounds, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, plaintext_flag, textFlag, ite_true]
      refine spec_bind (plaintext_span firstByte ascii (data.drop offset)) ?_
      intro text checkedText
      rw [textWire] at checkedText
      cases text with
      | Err error =>
        have outcome : plaintextSpan (tail.drop extensions.val.length) = .error error := checkedText.symm
        simp [outcome, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]
      | Ok text =>
        have outcome : plaintextSpan (tail.drop extensions.val.length) = .ok text.val := checkedText.symm
        simp [outcome, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]
  | refine spec_bind (plaintext_span firstByte ascii suffix) ?_
    intro result checked
    rw [bytes] at checked
    cases result with
    | Err error =>
      have wanted : plaintextSpan tail = .error error := checked.symm
      simp [wanted, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]
    | Ok text =>
      have wanted : plaintextSpan tail = .ok text.val := checked.symm
      obtain ⟨length, head, narrow, width, available⟩ := plaintext_span_length wanted
      have header := firstByte text
      rw [head] at header
      simp only [wanted, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        PlainTextValueInformationExtension.ascii_len, header]
      have cast : (UScalar.cast .Usize length).val = length.val := by scalar_tac
      have safe : (UScalar.cast .Usize length).val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
      refine spec_bind (UScalar.add_spec safe) ?_
      intro count computed
      have exactCount : count.val = text.val.length := by scalar_tac
      have safeOffset : (1#usize).val + count.val ≤ UScalar.max .Usize := by scalar_tac
      refine spec_bind (UScalar.add_spec safeOffset) ?_
      intro offset computedOffset
      have exactOffset : offset.val = text.val.length + 1 := by scalar_tac
      have inBounds : offset.val ≤ data.val.length := by simp [exactOffset, wire, available]
      have extensionsWire := suffix_bytes data offset tail 252#u8 wire _ exactOffset
      simp only [suffix_get data offset inBounds, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, extension_flag, high, ite_true]
      refine spec_bind (extension_span scan (data.drop offset)) ?_
      intro ext checkedExt
      rw [extensionsWire] at checkedExt
      cases ext with
      | Err error =>
        have outcome : extensionSpan (tail.drop text.val.length) = .error error := checkedExt.symm
        simp [outcome, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]
      | Ok extensions =>
        have outcome : extensionSpan (tail.drop text.val.length) = .ok extensions.val := checkedExt.symm
        simp [outcome, core.result.Result.Insts.CoreOpsTry.branch, mixedBlock, spec_ok]

theorem raw_vif_returns (firstByte : SliceFirst) (scan : StandardScan) (ascii : AsciiLaw)
    (len : ExactSizeLen) (data : Slice U8) : ∃ result, rawVif data = ok result := by
  cases wire : data.val with
  | nil =>
    refine ⟨.Err .DataTooShort, ?_⟩
    simp [rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
      firstByte data, wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | cons byte tail =>
    by_cases high : 128 ≤ byte.val
    · by_cases textFlag : byte.val % 128 = 124
      · have code : byte = 252#u8 := by scalar_tac
        subst byte
        obtain ⟨result, returned, _⟩ := as_return (both_extensions firstByte scan ascii len data tail wire)
        exact ⟨result, returned⟩
      · obtain ⟨result, returned, _⟩ := as_return (binary_extensions firstByte scan len data byte tail wire high textFlag)
        exact ⟨result, returned⟩
    · by_cases textFlag : byte.val % 128 = 124
      · have code : byte = 124#u8 := by scalar_tac
        subst byte
        obtain ⟨result, returned, _⟩ := as_return (plaintext_only firstByte ascii data tail wire)
        exact ⟨result, returned⟩
      · exact ⟨_, single_byte_block firstByte data byte tail wire (by omega) textFlag⟩

#print axioms raw_vif_returns
#print axioms both_extensions

#print axioms plaintext_only
#print axioms plaintext_span
#print axioms extension_span
#print axioms terminated_extensions
#print axioms unterminated_extensions
#print axioms extension_flag
#print axioms plaintext_flag
#print axioms binary_extensions

end ProductionVifWire
