import PlaintextVifSpec

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace PlaintextVifBlock

def withPlaintext (extensions : Option (List U8)) (bytes : List U8) :
    Except DataInformationError (Option (List U8) × List U8) :=
  (PlaintextVife.expected bytes).map (fun plaintext => (extensions, plaintext))

def withExtensions (bytes : List U8) : Except DataInformationError (Option (List U8) × List U8) :=
  match ValueExtensions.extensionLength 0 bytes with
  | .error error => .error error
  | .ok length => withPlaintext (some (bytes.take length)) (bytes.drop length)

theorem plaintext_correct (data : Slice U8) (tail : List U8) (wire : data.val = 124#u8 :: tail):
    parse data ⦃ agrees 124#u8 (withPlaintext none tail) ⦄ := by
  unfold parse ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    ValueInformationField.Insts.CoreConvertFromU8.from, plainExt,
    ValueInformationField.value_information_contains_ascii, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  apply spec_bind (PlaintextVife.new_correct (data.drop 1#usize))
  intro result checked
  have suffix : (data.drop 1#usize).val = tail := by simp [wire]
  rw [suffix] at checked
  cases result with
  | Err error =>
    have rejected : PlaintextVife.expected tail = .error error := checked
    simp [withPlaintext, Except.map, agrees, rejected]
  | Ok plaintext =>
    have accepted : PlaintextVife.expected tail = .ok plaintext.val := checked
    simp [withPlaintext, Except.map, agrees, accepted]

private theorem length_fits (tail : List U8) (length : Nat)
    (parsed : ValueExtensions.extensionLength 0 tail = .ok length) : length ≤ tail.length := by
  let continued := (tail.takeWhile (fun byte => decide (128 ≤ byte.val))).length
  have bounded : continued ≤ tail.length :=
    (List.takeWhile_sublist (l := tail) (fun byte : U8 => decide (128 ≤ byte.val))).length_le
  simp only [ValueExtensions.extensionLength, Nat.zero_add] at parsed
  change (if 10 ≤ continued then
    if 10 < tail.length then .error DataInformationError.InvalidValueInformation
    else .error DataInformationError.DataTooShort
    else if continued = tail.length then .error DataInformationError.DataTooShort
    else .ok (continued + 1)) = Except.ok length at parsed
  by_cases limit : 10 ≤ continued
  · by_cases over : 10 < tail.length <;> simp [limit, over] at parsed
  · by_cases exhausted : continued = tail.length
    · have short : ¬10 ≤ tail.length := exhausted ▸ limit
      simp [exhausted, short] at parsed
    · simp [limit, exhausted] at parsed
      omega

set_option maxHeartbeats 2000000 in
theorem extended_plaintext_correct (data : Slice U8) (tail : List U8)
    (wire : data.val = 252#u8 :: tail) :
    parse data ⦃ agrees 252#u8 (withExtensions tail) ⦄ := by
  unfold parse ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    ValueInformationField.Insts.CoreConvertFromU8.from, combinedExt,
    ValueInformationField.value_information_contains_ascii, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  apply spec_bind (spec_and (ValueExtensions.new_correct (data.drop 1#usize))
    (ValueExtensions.new_success_bounds (data.drop 1#usize)))
  intro result ⟨checked, bounds⟩
  have tailEq : (data.drop 1#usize).val = tail := by simp [wire]
  rw [tailEq] at checked bounds
  cases result with
  | Err error =>
    have rejected : ValueExtensions.extensionLength 0 tail = .error error := checked
    simp [withExtensions, rejected, agrees, spec_ok]
  | Ok extension =>
    obtain ⟨length, parsed, exactExtension⟩ := checked
    obtain ⟨positive, small, fits⟩ := bounds
    simp only [ValueInformationFieldExtensions.byte_len, bind_ok]
    step
    have offsetValue : offset.val = 1 + length := by
      simpa [Slice.len, exactExtension, Nat.min_eq_left (length_fits tail length parsed)] using offset_post
    have within : offset.val ≤ tail.length + 1 := by have := length_fits tail length parsed; omega
    have suffix : (data.drop offset).val = tail.drop length := by
      simp [wire, offsetValue, Nat.add_comm]
    simp [within]
    apply spec_bind (PlaintextVife.new_correct (data.drop offset))
    intro result checked
    rw [suffix] at checked
    cases result with
    | Err error =>
      have rejected : PlaintextVife.expected (tail.drop length) = .error error := checked
      simp [withExtensions, parsed, withPlaintext, Except.map, agrees, rejected]
    | Ok plaintext =>
      have accepted : PlaintextVife.expected (tail.drop length) = .ok plaintext.val := checked
      simp [withExtensions, parsed, exactExtension, withPlaintext, Except.map, agrees, accepted]

#print axioms plaintext_correct
#print axioms extended_plaintext_correct

def expected (vif : U8) (tail : List U8) : Except DataInformationError (Option (List U8) × List U8) :=
  if vif = 0xFC#u8 then withExtensions tail else withPlaintext none tail

theorem text_correct (data : Slice U8) (vif : U8) (tail : List U8)
    (wire : data.val = vif :: tail) (text : vif = 0x7C#u8 ∨ vif = 0xFC#u8) :
    parse data ⦃ agrees vif (expected vif tail) ⦄ := by
  rcases text with rfl | rfl
  · simpa [expected] using plaintext_correct data tail wire
  · simpa [expected] using extended_plaintext_correct data tail wire

theorem size_le_input (first : U8) (tail : List U8) (block : ValueInformationBlock)
    (agreement : agrees first (expected first tail) (.Ok block)) :
    RecordHeaderSize.vifSize block ≤ tail.length + 1 := by
  apply header_size_le_of_expected first tail block (expected first tail) agreement
  intro extensions plaintext accepted
  by_cases extended : first = 0xFC#u8
  · cases parsedExtensions : ValueExtensions.extensionLength 0 tail with
    | error error => simp [expected, extended, withExtensions, parsedExtensions] at accepted
    | ok length =>
      cases parsedText : PlaintextVife.expected (tail.drop length) with
      | error error =>
        simp [expected, extended, withExtensions, parsedExtensions, withPlaintext,
          parsedText, Except.map] at accepted
      | ok bytes =>
        simp [expected, extended, withExtensions, parsedExtensions, withPlaintext,
          parsedText, Except.map] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨fits, exactSize⟩ := plaintext_length _ _ parsedText
        simp [extensionLength, List.length_take, List.length_drop] at fits ⊢
        omega
  · cases parsedText : PlaintextVife.expected tail with
    | error error => simp [expected, extended, withPlaintext, Except.map, parsedText] at accepted
    | ok bytes =>
      simp [expected, extended, withPlaintext, Except.map, parsedText] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simpa [extensionLength] using plaintext_length _ _ parsedText

#print axioms size_le_input

theorem length_error_example (data : Slice U8) (wire : data.val = [0xFC#u8, 0x0A#u8]): parse data ⦃ result => result = .Err .DataTooShort ⦄ := by
  apply spec_mono (text_correct data 0xFC#u8 [0x0A#u8] wire (Or.inr rfl))
  intro result parsed
  have prediction : expected 0xFC#u8 [0x0A#u8] = .error .DataTooShort := by rfl
  cases result with
  | Ok block => simp [agrees, prediction] at parsed
  | Err actual => simpa [agrees, prediction, eq_comm] using parsed

#print axioms length_error_example

end PlaintextVifBlock
