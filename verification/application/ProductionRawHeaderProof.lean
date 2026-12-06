import ProductionConsumption

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information

namespace ProductionRawHeader

abbrev difHint :=
  DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.size_hint

noncomputable abbrev difLen :=
  core.iter.traits.exact_size.ExactSizeIterator.len.default
    DataInformationFieldExtensions.Insts.CoreIterTraitsExact_sizeExactSizeIteratorDataInformationFieldExtension

def ExactSizeLen : Prop :=
  ∀ ext : DataInformationFieldExtensions, ∀ length : Usize,
    difHint ext = ok (length, some length) → difLen ext = ok length

theorem dif_hint (ext : DataInformationFieldExtensions) :
    difHint ext = ok (ext.len, some ext.len) := rfl

def extSize (ext : Option (Slice U8)) : Nat :=
  (ext.map (fun bytes => bytes.val.length)).getD 0

def difSize (dib : DataInformationBlock) : Nat := 1 + extSize dib.data_information_field_extension

def vifSize (vib : ValueInformationBlock) : Nat :=
  1 + extSize vib.value_information_extension +
    (vib.plaintext_vife.map (fun text => 1 + (text.val.head?.map UScalar.val).getD 0)).getD 0

def rawSize (raw : RawDataRecordHeader) : Nat :=
  difSize raw.data_information_block + (raw.value_information_block.map vifSize).getD 0

def SliceFirst : Prop :=
  ∀ text : PlainTextValueInformationExtension, core.slice.Slice.first text = ok text.val.head?

theorem dif_size_exact (law : ExactSizeLen) (dib : DataInformationBlock)
    (fits : difSize dib ≤ Usize.max) :
    dib.get_size ⦃ size => size.val = difSize dib ⦄ := by
  rcases dib with ⟨field, (_ | ext)⟩
  · simp [DataInformationBlock.get_size, core.option.Option.as_ref, difSize, extSize, spec_ok]
  · have exactLen := law ext ext.len (dif_hint ext)
    simp only [DataInformationBlock.get_size, core.option.Option.as_ref, bind_ok, exactLen]
    apply spec_mono (Usize.add_spec (x := 1#usize) (y := ext.len) (by simpa [difSize, extSize, Slice.len] using fits))
    intro size total
    simpa [difSize, extSize, Slice.len] using total

private theorem extension_exact (vib : ValueInformationBlock) :
    vib.proof_extension_size ⦃ size => size.val = extSize vib.value_information_extension ⦄ := by
  rcases vib with ⟨field, (_ | ext), text⟩ <;>
    simp [ValueInformationBlock.proof_extension_size, core.option.Option.as_ref,
      ValueInformationFieldExtensions.proof_byte_len, Slice.len, extSize, spec_ok]

private theorem headBound (text : PlainTextValueInformationExtension) :
    (text.val.head?.map UScalar.val).getD 0 ≤ 255 := by
  cases bytes : text.val with
  | nil => simp
  | cons byte tail =>
    have : byte.val < 256 := by scalar_tac
    simp
    omega

private theorem plaintext_exact (law : SliceFirst) (vib : ValueInformationBlock) :
    vib.proof_plaintext_size ⦃ size =>
      size.val = (vib.plaintext_vife.map (fun text => 1 + (text.val.head?.map UScalar.val).getD 0)).getD 0 ⦄ := by
  rcases vib with ⟨field, ext, (_ | text)⟩
  · simp [ValueInformationBlock.proof_plaintext_size, core.option.Option.as_ref, spec_ok]
  simp only [ValueInformationBlock.proof_plaintext_size, core.option.Option.as_ref, bind_ok,
    PlainTextValueInformationExtension.ascii_len, law text]
  have bound := headBound text
  have maxBound : 256 ≤ Usize.max := by scalar_tac
  cases bytes : text.val with
  | nil =>
    simp only [bytes, List.head?_nil, Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, bind_ok]
    exact spec_mono (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac)) (by
      intro out equality
      simpa using equality)
  | cons byte tail =>
    simp [bytes] at bound ⊢
    have castBound : byte.val ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; omega
    have exactCast := UScalar.cast_inBounds_spec (tgt_ty := .Usize) byte castBound
    have castEq : (UScalar.cast .Usize byte).val = byte.val := (spec_ok (UScalar.cast .Usize byte)).mp (by simpa only [lift] using exactCast)
    have one : (1#usize).val = 1 := rfl
    apply spec_mono (Usize.add_spec (y := 1#usize) (by omega))
    intro out equality
    omega

private theorem vif_exact (law : SliceFirst) (vib : ValueInformationBlock)
    (fits : vifSize vib ≤ Usize.max) :
    vib.get_size ⦃ size => size.val = vifSize vib ⦄ := by
  unfold ValueInformationBlock.get_size vifSize
  apply spec_bind (extension_exact vib)
  intro ext extLen
  unfold vifSize at fits
  have one : (1#usize).val = 1 := rfl
  apply spec_bind (Usize.add_spec (x := 1#usize) (y := ext) (by omega))
  intro start startLen
  apply spec_bind (plaintext_exact law vib)
  intro text textLen
  apply spec_mono (Usize.add_spec (x := start) (y := text) (by omega))
  intro size sum
  omega

theorem raw_exact (len : ExactSizeLen) (first : SliceFirst) (raw : RawDataRecordHeader)
    (fits : rawSize raw ≤ Usize.max) :
    raw.get_size ⦃ size => size.val = rawSize raw ∧ 0 < size.val ⦄ := by
  unfold RawDataRecordHeader.get_size
  unfold rawSize at fits
  apply spec_bind (dif_size_exact len raw.data_information_block (by omega))
  intro dif difLen
  have positive : 0 < dif.val := by rw [difLen]; simp [difSize]
  cases kind : raw.value_information_block with
  | none => simp [rawSize, kind, difLen, spec_ok, difSize]
  | some vif =>
    have vifFits : vifSize vif ≤ Usize.max := by simp [kind] at fits; omega
    apply spec_bind (vif_exact first vif vifFits)
    intro value valueLen
    have addFits : dif.val + value.val ≤ Usize.max := by simp [kind] at fits; omega
    apply spec_mono (Usize.add_spec addFits)
    intro size sum
    simp [rawSize, kind]
    omega

theorem decoded_bound (raw : RawDataRecordHeader)
    (dife : extSize raw.data_information_block.data_information_field_extension ≤ 10)
    (vife : ∀ vif, raw.value_information_block = some vif → extSize vif.value_information_extension ≤ 10) :
    rawSize raw ≤ 278 := by
  unfold rawSize difSize
  cases kind : raw.value_information_block with
  | none => simp; omega
  | some vib =>
    have extension := vife vib kind
    have text : (vib.plaintext_vife.map (fun text => 1 + (text.val.head?.map UScalar.val).getD 0)).getD 0 ≤ 256 := by
      cases value : vib.plaintext_vife with
      | none => simp
      | some text =>
        have := headBound text
        simp
        omega
    simp [vifSize]
    omega

theorem decoded_positive (len : ExactSizeLen) (first : SliceFirst) (raw : RawDataRecordHeader)
    (dife : extSize raw.data_information_block.data_information_field_extension ≤ 10)
    (vife : ∀ vif, raw.value_information_block = some vif → extSize vif.value_information_extension ≤ 10) :
    raw.get_size ⦃ size => 0 < size.val ∧ size.val ≤ 278 ⦄ := by
  have bound := decoded_bound raw dife vife
  have usize : 278 ≤ Usize.max := by scalar_tac
  apply spec_mono (raw_exact len first raw (by omega))
  intro size ⟨exactSize, positive⟩
  exact ⟨positive, by omega⟩

#print axioms dif_hint
#print axioms raw_exact
#print axioms decoded_bound
#print axioms decoded_positive

end ProductionRawHeader
