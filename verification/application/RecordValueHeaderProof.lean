import OrderedPlaintextProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information

noncomputable section
namespace RecordValueHeader

abbrev parse := ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from

private theorem extension_bit (field : ValueInformationField) :
    field.has_extension = ok (decide (128 ≤ field.data.val)) := by
  by_cases high : 128 ≤ field.data.val
  · have mask : (field.data &&& 128#u8) ≠ 0#u8 := by
      intro zero
      have := (ValueExtensions.highBit field.data).mp zero
      omega
    simp [ValueInformationField.has_extension, lift, high, mask]
  · have mask := (ValueExtensions.highBit field.data).mpr (Nat.lt_of_not_ge high)
    simp [ValueInformationField.has_extension, lift, high, mask]

def binaryAgrees (first : U8) (tail : List U8) : core.result.Result ValueInformationBlock DataInformationError → Prop
  | .Ok block =>
    block.value_information.data = first ∧ block.plaintext_vife = none ∧
      if first.val < 128 then block.value_information_extension = none
      else ∃ extension, block.value_information_extension = some extension ∧
        ValueExtensions.agrees tail (ValueExtensions.extensionLength 0 tail) (.Ok extension)
  | .Err error => 128 ≤ first.val ∧ ValueExtensions.extensionLength 0 tail = .error error

theorem empty_rejected (data : Slice U8) (empty : data.val = []) :
    parse data = ok (.Err .DataTooShort) := by
  simp [parse, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    core.slice.Slice.is_empty, empty]

theorem binary_correct (data : Slice U8) (first : U8) (tail : List U8)
    (wire : data.val = first :: tail)
    (binary : first ≠ 0x7C#u8 ∧ first ≠ 0xFC#u8) :
    parse data ⦃ binaryAgrees first tail ⦄ := by
  unfold parse ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    ValueInformationField.Insts.CoreConvertFromU8.from, extension_bit,
    ValueInformationField.value_information_contains_ascii, binary.1, binary.2]
  by_cases extended : 128 ≤ first.val
  · have room : 1 ≤ data.val.length := by simp [wire]
    simp [extended, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      room, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (spec_and (ValueExtensions.new_correct (data.drop 1#usize))
      (ValueExtensions.new_success_bounds (data.drop 1#usize)))
    intro outcome checked
    have bytes : (data.drop 1#usize).val = tail := by simp [wire]
    cases outcome with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok, binaryAgrees, extended, ValueExtensions.agrees, bytes]
        using checked.1
    | Ok ext =>
      have size : ext.val.length ≤ 10 := checked.2.2.1
      have offsetFits : (1#usize).val + (Slice.len ext).val ≤ Usize.max := by scalar_tac
      have bounded := Usize.add_spec (x := 1#usize) (y := Slice.len ext) offsetFits
      have byteLength : ext.byte_len = ok (Slice.len ext) := rfl
      have matched := checked.1
      have high := Nat.not_lt_of_ge extended
      cases total : 1#usize + Slice.len ext with
      | ret n => simp_all [binaryAgrees]
      | vis effect k => simp [total] at bounded
      | div => simp [total] at bounded
  · simp [extended, spec_ok, binaryAgrees, Nat.lt_of_not_ge extended]


#print axioms empty_rejected
#print axioms binary_correct

def headerAgrees (input : List U8) : core.result.Result ValueInformationBlock DataInformationError → Prop :=
  match input with
  | [] => (· = .Err .DataTooShort)
  | first :: tail =>
    if first = 0x7C#u8 ∨ first = 0xFC#u8 then PlaintextVifBlock.agrees first (PlaintextVifBlock.expected first tail)
    else binaryAgrees first tail

theorem parse_correct (data : Slice U8) :
    parse data ⦃ headerAgrees data.val ⦄ := by
  cases wire : data.val with
  | nil => simp [empty_rejected data wire, headerAgrees, spec_ok]
  | cons first tail =>
    by_cases text : first = 0x7C#u8 ∨ first = 0xFC#u8
    · simpa [headerAgrees, text, PlaintextVifBlock.parse, parse] using PlaintextVifBlock.text_correct data first tail wire text
    · have binary : first ≠ 0x7C#u8 ∧ first ≠ 0xFC#u8 := not_or.mp text
      simpa [headerAgrees, text] using binary_correct data first tail wire binary

private theorem binary_size_le_input (first : U8) (tail : List U8) (block : ValueInformationBlock)
    (agreed : binaryAgrees first tail (.Ok block)) :
    RecordHeaderSize.vifSize block ≤ tail.length + 1 := by
  obtain ⟨_, noText, extension⟩ := agreed
  by_cases short : first.val < 128
  · simp [short] at extension
    simp [RecordHeaderSize.vifSize, noText, extension]
  · simp only [short, ↓reduceIte] at extension
    obtain ⟨ext, found, length, _, bytes⟩ := extension
    simp [RecordHeaderSize.vifSize, noText, found, bytes]
    omega

theorem size_le_input (bytes : List U8) (block : ValueInformationBlock)
    (agreed : headerAgrees bytes (.Ok block)) : RecordHeaderSize.vifSize block ≤ bytes.length := by
  cases bytes with
  | nil => simp [headerAgrees] at agreed
  | cons first tail =>
    by_cases text : first = 0x7C#u8 ∨ first = 0xFC#u8
    · exact PlaintextVifBlock.size_le_input first tail block (by simpa [headerAgrees, text] using agreed)
    · exact binary_size_le_input first tail block (by simpa [headerAgrees, text] using agreed)

#print axioms size_le_input
#print axioms parse_correct

end RecordValueHeader
