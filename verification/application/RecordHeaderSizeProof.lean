import DataFieldProof

open Aeneas Aeneas.Std m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information

namespace RecordHeaderSize


open WP m_bus_application_layer.value_information

def difSize (dib : DataInformationBlock) : Nat :=
  1 + (dib.data_information_field_extension.map (fun extension => extension.val.length)).getD 0

def textSize (plaintext : PlainTextValueInformationExtension) : Nat :=
  1 + (plaintext.val.head?.map UScalar.val).getD 0

def vifSize (vib : ValueInformationBlock) : Nat :=
  1 + (vib.value_information_extension.map (fun extension => extension.val.length)).getD 0 +
    (vib.plaintext_vife.map textSize).getD 0

def rawSize (header : RawDataRecordHeader) : Nat :=
  difSize header.data_information_block + (header.value_information_block.map vifSize).getD 0

private theorem dif_extension_size (dib : DataInformationBlock) :
    dib.extension_size ⦃ size =>
      size.val = (dib.data_information_field_extension.map (fun extension => extension.val.length)).getD 0 ⦄ := by
  rcases dib with ⟨field, (_ | extension)⟩ <;>
    simp [DataInformationBlock.extension_size, core.option.Option.Insts.CoreCloneClone.clone,
      DataInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone,
      DataInformationFieldExtensions.byte_len, Slice.len, spec_ok]

theorem dif_size_exact (dib : DataInformationBlock) (fits : difSize dib ≤ Usize.max) :
    dib.get_size ⦃ size => size.val = difSize dib ⦄ := by
  unfold DataInformationBlock.get_size
  apply spec_bind (dif_extension_size dib)
  intro extensionSize exactSize
  apply spec_mono (Usize.add_spec (x := 1#usize) (y := extensionSize) (by simpa [difSize, exactSize] using fits))
  intro size total
  simpa [difSize, exactSize] using total

private theorem ascii_size (plaintext : PlainTextValueInformationExtension) :
    plaintext.ascii_len ⦃ size => size.val = (plaintext.val.head?.map UScalar.val).getD 0 ⦄ := by
  cases bytes : plaintext.val with
  | nil => simp [PlainTextValueInformationExtension.ascii_len, core.slice.Slice.is_empty, bytes, spec_ok]
  | cons head tail =>
    simp [PlainTextValueInformationExtension.ascii_len, core.slice.Slice.is_empty,
      Slice.index_usize, bytes, spec_ok]

private theorem vif_extension_size (vib : ValueInformationBlock) :
    vib.extension_size ⦃ size =>
      size.val = (vib.value_information_extension.map (fun extension => extension.val.length)).getD 0 ⦄ := by
  rcases vib with ⟨field, (_ | extension), plaintext⟩ <;>
    simp [ValueInformationBlock.extension_size, core.option.Option.Insts.CoreCloneClone.clone,
      ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone,
      ValueInformationFieldExtensions.byte_len, Slice.len, spec_ok]

private theorem vif_text_size (vib : ValueInformationBlock) :
    vib.plaintext_size ⦃ size => size.val = (vib.plaintext_vife.map textSize).getD 0 ⦄ := by
  rcases vib with ⟨field, extension, (_ | plaintext)⟩
  · simp [ValueInformationBlock.plaintext_size, core.option.Option.Insts.CoreCloneClone.clone, spec_ok]
  simp [ValueInformationBlock.plaintext_size, core.option.Option.Insts.CoreCloneClone.clone,
    PlainTextValueInformationExtension.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
  apply spec_bind (ascii_size plaintext)
  intro size exactSize
  have lengthBound : (plaintext.val.head?.map UScalar.val).getD 0 ≤ 255 := by
    cases bytes : plaintext.val with
    | nil => simp
    | cons byte tail =>
      have : byte.val < 256 := by scalar_tac
      simp
      omega
  have maxBound : 256 ≤ Usize.max := by scalar_tac
  have one : (1#usize).val = 1 := rfl
  apply spec_mono (Usize.add_spec (x := size) (y := 1#usize) (by omega))
  intro result total
  simp [textSize]
  omega

theorem vif_size_exact (vib : ValueInformationBlock) (fits : vifSize vib ≤ Usize.max) :
    vib.get_size ⦃ size => size.val = vifSize vib ⦄ := by
  unfold ValueInformationBlock.get_size
  apply spec_bind (vif_extension_size vib)
  intro extensionSize extensionExact
  have one : (1#usize).val = 1 := rfl
  unfold vifSize at fits
  have initial := Usize.add_spec (x := 1#usize) (y := extensionSize) (by omega)
  apply spec_bind initial
  intro start startExact
  apply spec_bind (vif_text_size vib)
  intro plaintextSize plaintextExact
  apply spec_mono (Usize.add_spec (x := start) (y := plaintextSize) (by omega))
  intro size total
  unfold vifSize
  omega

theorem raw_size_exact (raw : RawDataRecordHeader) (fits : rawSize raw ≤ Usize.max) :
    raw.get_size ⦃ size => size.val = rawSize raw ⦄ := by
  unfold RawDataRecordHeader.get_size
  unfold rawSize at fits
  apply spec_bind (dif_size_exact raw.data_information_block (by omega))
  intro dif difExact
  cases kind : raw.value_information_block with
  | none => simp [rawSize, kind, difExact, spec_ok]
  | some vib =>
    have vifFits : vifSize vib ≤ Usize.max := by simp [kind] at fits; omega
    apply spec_bind (vif_size_exact vib vifFits)
    intro vif vifExact
    have sumFits : dif.val + vif.val ≤ Usize.max := by simp [kind] at fits; omega
    apply spec_mono (Usize.add_spec sumFits)
    intro size total
    simp [rawSize, kind]
    omega

theorem raw_size_returned (raw : RawDataRecordHeader) (size : Usize)
    (exactSize : size.val = rawSize raw) : raw.get_size = Result.ok size := by
  have fits : rawSize raw ≤ Usize.max := by rw [← exactSize]; scalar_tac
  have sized := raw_size_exact raw fits
  cases returned : raw.get_size with
  | ret value =>
    rw [returned] at sized
    have same : value.val = rawSize raw := (spec_ok value).mp sized
    exact congrArg Result.ok (UScalar.eq_of_val_eq (same.trans exactSize.symm))
  | vis effect continuation => simp [returned] at sized
  | div => simp [returned] at sized

#print axioms dif_size_exact
#print axioms vif_size_exact
#print axioms raw_size_exact
#print axioms raw_size_returned

private theorem sum_value {left right total : Usize} (added : left + right = Result.ok total) :
    total.val = left.val + right.val := by
  have addition := UScalar.add_equiv left right
  rw [added] at addition
  simpa using addition.2.1

theorem positive (header : RawDataRecordHeader) (size : Usize)
    (returned : header.get_size = Result.ok size) : 0 < size.val := by
  unfold RawDataRecordHeader.get_size at returned
  obtain ⟨difSize, difReturned, combined⟩ := DataField.bind_returns returned
  unfold DataInformationBlock.get_size at difReturned
  obtain ⟨extensionLength, _, added⟩ := DataField.bind_returns difReturned
  have difSizeValue : difSize.val = 1 + extensionLength.val := sum_value added
  cases meaning : header.value_information_block with
  | none =>
    have same : difSize = size := Result.ok_injective (by simpa [meaning] using combined)
    subst size
    omega
  | some vif =>
    have addition : Std.bind (vif.get_size) (fun i => difSize + i) = Result.ok size := by
      simpa [meaning] using combined
    obtain ⟨vifSize, _, summed⟩ := DataField.bind_returns addition
    have sizeValue := sum_value summed
    omega

#print axioms positive

end RecordHeaderSize
