import PlaintextVifSpec

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace PlaintextVifBlock

def plaintextFirst (extended : Bool) (bytes : List U8) :
    Except DataInformationError (Option (List U8) × List U8) :=
  match PlaintextVife.expected bytes with
  | .error error => .error error
  | .ok plaintext =>
    if extended then
      let remaining := bytes.drop plaintext.length
      match ValueExtensions.extensionLength 0 remaining with
      | .error error => .error error
      | .ok length => .ok (some (remaining.take length), plaintext)
    else .ok (none, plaintext)

private theorem asciiLength (plaintext : PlainTextValueInformationExtension) (count : U8)
    (contents : List U8) (bytes : plaintext.val = count :: contents) :
    PlainTextValueInformationExtension.ascii_len plaintext ⦃ size => size.val = count.val ⦄ := by
  simp [PlainTextValueInformationExtension.ascii_len, core.slice.Slice.is_empty,
    Slice.index_usize, bytes, spec_ok]

set_option maxHeartbeats 2000000 in
theorem plaintext_first_correct (data : Slice U8) (tail : List U8) (vif : U8)
    (wire : data.val = vif :: tail) (plaintextVif : vif = 124#u8 ∨ vif = 252#u8):
    parse data ⦃ agrees vif (plaintextFirst (decide (vif = 252#u8)) tail) ⦄ := by
  have containsAscii : ValueInformationField.value_information_contains_ascii ⟨vif⟩ = ok true := by
    rcases plaintextVif with rfl | rfl <;> simp [ValueInformationField.value_information_contains_ascii]
  unfold parse ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    ValueInformationField.Insts.CoreConvertFromU8.from, containsAscii, core.slice.Slice.get,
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
    simp [plaintextFirst, agrees, rejected]
  | Ok plaintext =>
    have accepted : PlaintextVife.expected tail = .ok plaintext.val := checked
    obtain ⟨count, contents, exactTail, bound, fits, _, bytes, size⟩ :=
      PlaintextVife.success_fields tail plaintext checked
    simp only [bind_ok]
    apply spec_bind (asciiLength plaintext count (contents.take count.val) bytes)
    intro asciiSize asciiSize_val
    step
    step
    have offsetValue : offset.val = plaintext.val.length + 1 := by
      have one : (1#usize).val = 1 := rfl
      omega
    have within : offset.val ≤ tail.length + 1 := by
      simp only [exactTail, List.length_cons]
      omega
    have extensionSuffix : (data.drop offset).val = tail.drop plaintext.val.length := by
      simp [wire, offsetValue, Nat.add_comm]
    rcases plaintextVif with rfl | rfl
    · simp [plainExt, plaintextFirst, agrees, accepted]
    · simp [combinedExt, within]
      apply spec_bind (ValueExtensions.new_correct (data.drop offset))
      intro result checked
      rw [extensionSuffix] at checked
      cases result with
      | Err error =>
        have rejected : ValueExtensions.extensionLength 0 (tail.drop plaintext.val.length) =
            .error error := checked
        simp [plaintextFirst, agrees, accepted, rejected]
      | Ok extension =>
        obtain ⟨length, acceptedExtension, exactExtension⟩ := checked
        simp [plaintextFirst, agrees, accepted, acceptedExtension, exactExtension]

#print axioms plaintext_first_correct

def expected (vif : U8) (tail : List U8) : Except DataInformationError (Option (List U8) × List U8) :=
  plaintextFirst (decide (vif = 0xFC#u8)) tail

theorem text_correct (data : Slice U8) (vif : U8) (tail : List U8)
    (wire : data.val = vif :: tail) (text : vif = 0x7C#u8 ∨ vif = 0xFC#u8) :
    parse data ⦃ agrees vif (expected vif tail) ⦄ :=
  plaintext_first_correct data tail vif wire text

theorem size_le_input (first : U8) (tail : List U8) (block : ValueInformationBlock)
    (agreement : agrees first (expected first tail) (.Ok block)) :
    RecordHeaderSize.vifSize block ≤ tail.length + 1 := by
  apply header_size_le_of_expected first tail block (expected first tail) agreement
  intro extensions plaintext accepted
  cases parsedText : PlaintextVife.expected tail with
  | error error => simp [expected, plaintextFirst, parsedText] at accepted
  | ok bytes =>
    obtain ⟨fits, exactSize⟩ := plaintext_length _ _ parsedText
    by_cases extended : first = 0xFC#u8
    · cases parsedExtensions : ValueExtensions.extensionLength 0 (tail.drop bytes.length) with
      | error error =>
        simp [expected, plaintextFirst, extended, parsedText, parsedExtensions] at accepted
      | ok length =>
        simp [expected, plaintextFirst, extended, parsedText, parsedExtensions] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        simp [extensionLength, List.length_take, List.length_drop]
        omega
    · simp [expected, plaintextFirst, extended, parsedText] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simpa [extensionLength] using plaintext_length _ _ parsedText

#print axioms size_le_input

theorem length_error_example (data : Slice U8) (wire : data.val = [0xFC#u8, 0x0A#u8]): parse data ⦃ result => result = .Err .InvalidValueInformation ⦄ := by
  apply spec_mono (text_correct data 0xFC#u8 [0x0A#u8] wire (Or.inr rfl))
  intro result parsed
  have prediction : expected 0xFC#u8 [0x0A#u8] = .error .InvalidValueInformation := by rfl
  cases result with
  | Ok block => simp [agrees, prediction] at parsed
  | Err actual => simpa [agrees, prediction, eq_comm] using parsed

#print axioms length_error_example

end PlaintextVifBlock
