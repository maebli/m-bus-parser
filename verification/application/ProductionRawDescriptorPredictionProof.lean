import ProductionRecordHeaderTotalProof
import WiredRecordCursorProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionRawDescriptorPrediction

abbrev DibView := U8 × Option (List U8)

def dib (data : List U8) : Except DataInformationError DibView :=
  match data with
  | [] => .error .NoData
  | first :: tail =>
    if ProductionDib.continued first then
      let count := (tail.takeWhile ProductionDib.continued).length + 1
      if 10 < count then .error .DataTooLong
      else if tail.length < count then .error .DataTooShort
      else .ok (first, some (tail.take count))
    else .ok (first, none)

def dibView (result : core.result.Result DataInformationBlock DataInformationError) :
    Except DataInformationError DibView :=
  match result with
  | .Err error => .error error
  | .Ok header => .ok (header.data_information_field.data, header.data_information_field_extension.map (·.val))

set_option linter.unusedSimpArgs false in
private theorem dib_correct (data : Slice U8) :
    ProductionDib.parse data ⦃ result => dibView result = dib data.val ⦄ := by
  have split : core.slice.Slice.split_first data ⦃ ProductionDib.splitAgrees data.val ⦄ := by
    rw [ProductionHeaderStd.split_exact]
    cases wire : data.val <;> simp [spec_ok, ProductionDib.splitAgrees, wire]
  apply spec_mono (ProductionDib.header_correct data split ProductionHeaderStd.dife_count_exact)
  intro result agrees
  cases wire : data.val with
  | nil => simp [ProductionDib.headerAgrees, wire] at agrees; simp [wire, agrees, dib, dibView]
  | cons byte tail =>
    by_cases high : ProductionDib.continued byte
    · by_cases tooLong : 10 < (tail.takeWhile ProductionDib.continued).length + 1
      · simp [ProductionDib.headerAgrees, wire, high, tooLong] at agrees
        simp [dibView, agrees, dib, wire, high, tooLong]
      · by_cases tooShort : tail.length < (tail.takeWhile ProductionDib.continued).length + 1
        · simp [ProductionDib.headerAgrees, wire, high, tooLong, tooShort] at agrees
          simp [dibView, agrees, dib, wire, high, tooLong, tooShort]
        · simp only [ProductionDib.headerAgrees, wire, high, Bool.not_true, Bool.false_eq_true,
            ite_false, tooLong, tooShort] at agrees
          cases result with
          | Err error => contradiction
          | Ok block =>
            rcases block with ⟨head, _ | found⟩
            · contradiction
            · simp [dib, wire, high, tooLong, tooShort, dibView, agrees.1, agrees.2]
    · simp [ProductionDib.headerAgrees, wire, high] at agrees
      simp [dibView, agrees, dib, wire, high]

abbrev VibView := U8 × Option (List U8) × Option (List U8)

def vib (data : List U8) : Except DataInformationError VibView :=
  match data with
  | [] => .error .DataTooShort
  | byte :: tail =>
    if byte.val % 128 = 124 then
      if 128 ≤ byte.val then (ProductionVifWire.mixedSpan tail).map fun (ext, text) => (byte, some ext, some text)
      else (ProductionVifWire.plaintextSpan tail).map fun text => (byte, none, some text)
    else if 128 ≤ byte.val then (ProductionVifWire.extensionSpan tail).map fun ext => (byte, some ext, none)
    else .ok (byte, none, none)

def vibView (result : core.result.Result ValueInformationBlock DataInformationError) :
    Except DataInformationError VibView :=
  match result with
  | .Err error => .error error
  | .Ok block =>
    .ok (block.value_information.data, block.value_information_extension.map (·.val), block.plaintext_vife.map (·.val))

set_option linter.unusedSimpArgs false in
theorem vib_correct (data : Slice U8) :
    ProductionVifWire.rawVif data ⦃ result => vibView result = vib data.val ⦄ := by
  have first : ProductionVifWire.SliceFirst := fun _ => rfl
  have scan := ProductionHeaderStd.vif_scan_exact
  have len := ProductionHeaderStd.vife_len_exact
  have ascii := TrustedRustStdModel.slice_ascii_exact
  cases wire : data.val with
  | nil =>
    have failed : ProductionVifWire.rawVif data = ok (.Err .DataTooShort) := by
      simp [ProductionVifWire.rawVif, ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
        first data, wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    rw [failed, spec_ok]
    simp [wire, vib, vibView]
  | cons byte tail =>
    by_cases high : 128 ≤ byte.val
    · by_cases text : byte.val % 128 = 124
      · have full : byte = 252#u8 := by scalar_tac
        subst byte
        apply spec_mono (ProductionVifWire.both_extensions first scan ascii len data tail wire)
        intro result agrees
        cases span : ProductionVifWire.mixedSpan tail with
        | error error =>
          cases result <;> simp_all [ProductionVifWire.mixedBlock, vib, vibView, Except.map]
        | ok pair =>
          obtain ⟨ext, plaintext⟩ := pair
          cases result <;> simp_all [ProductionVifWire.mixedBlock, vib, vibView, Except.map]
      · apply spec_mono (ProductionVifWire.binary_extensions first scan len data byte tail wire high text)
        intro result agrees
        cases span : ProductionVifWire.extensionSpan tail <;> cases result <;>
          simp_all [ProductionVifWire.extensionBlock, vib, vibView, Except.map]
    · by_cases text : byte.val % 128 = 124
      · have plain : byte = 124#u8 := by scalar_tac
        subst byte
        apply spec_mono (ProductionVifWire.plaintext_only first ascii data tail wire)
        intro result agrees
        cases span : ProductionVifWire.plaintextSpan tail <;> cases result <;>
          simp_all [ProductionVifWire.plaintextBlock, vib, vibView, Except.map]
      · rw [ProductionVifWire.single_byte_block first data byte tail wire (by omega) text, spec_ok]
        simp [vibView, vib, wire, high, text]

abbrev RawView := DibView × Option VibView

def byteWidth (info : DibView) : Nat := 1 + (info.2.map List.length).getD 0

theorem dib_width_le (data : List U8) (info : DibView) (predicted : dib data = .ok info) :
    byteWidth info ≤ data.length := by
  cases data with
  | nil => simp [dib] at predicted
  | cons byte tail =>
    simp only [dib] at predicted
    split at predicted
    · split at predicted
      · contradiction
      · split at predicted
        · contradiction
        · obtain rfl := Except.ok.inj predicted
          simp [byteWidth, List.length_take]
          omega
    · obtain rfl := Except.ok.inj predicted
      simp [byteWidth]

def raw (data : List U8) : Except DataRecordError RawView :=
  match dib data with
  | .error error => .error (.DataInformationError error)
  | .ok info =>
    if info.1.val % 16 = 15 then .ok (info, none)
    else
      match vib (data.drop (byteWidth info)) with
      | .error error => .error (.DataInformationError error)
      | .ok value => .ok (info, some value)

def rawView (result : core.result.Result RawDataRecordHeader DataRecordError) : Except DataRecordError RawView :=
  match result with
  | .Err error => .error error
  | .Ok header =>
    let data := header.data_information_block
    .ok ((data.data_information_field.data, data.data_information_field_extension.map (·.val)),
      header.value_information_block.map fun value =>
        (value.value_information.data, value.value_information_extension.map (·.val), value.plaintext_vife.map (·.val)))

private theorem returned {α : Type} {program : Result α} {post : α → Prop} (checked : program ⦃ post ⦄) :
    ∃ value, program = ok value ∧ post value := by
  cases program with
  | ret value => exact ⟨value, rfl, (spec_ok _).mp checked⟩
  | vis e k => exact False.elim ((spec_vis e k).mp checked)
  | div => exact False.elim (spec_div.mp checked)

set_option linter.unusedSimpArgs false in
theorem raw_correct (data : Slice U8) :
    ProductionRecordHeaderTotal.rawHeader data ⦃ result => rawView result = raw data.val ⦄ := by
  obtain ⟨decoded, dibRun, predicted⟩ := returned (dib_correct data)
  unfold ProductionRecordHeaderTotal.rawHeader ProductionHeaderExtension.headerParse
    RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from
  change DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data = ok decoded at dibRun
  rw [dibRun, bind_ok]
  cases decoded with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok, raw, ← predicted, dibView, rawView]
  | Ok block =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have bounded := ProductionHeaderExtension.dif_block_bound data block dibRun
    have fits : ProductionRawHeader.difSize block ≤ Usize.max := by
      have cap : 11 ≤ Usize.max := by scalar_tac
      unfold ProductionRawHeader.difSize
      omega
    obtain ⟨offset, ran, width⟩ :=
      returned (ProductionRawHeader.dif_size_exact ProductionDifeLength.dife_len_exact block fits)
    rw [ran, bind_ok]
    have widthEq : offset.val =
        byteWidth (block.data_information_field.data, block.data_information_field_extension.map (·.val)) := by
      rw [width]
      cases ext : block.data_information_field_extension <;>
        simp [ext, ProductionRawHeader.difSize, ProductionRawHeader.extSize, byteWidth]
    rw [ProductionRecordIterator.special_flag]
    by_cases special : block.data_information_field.data.val % 16 = 15
    · simp [special, spec_ok, rawView, raw, ← predicted, dibView]
    · simp only [special, decide_false, bind_ok, Bool.false_eq_true, ite_false]
      have within : offset.val ≤ data.val.length := by
        rw [widthEq]
        exact dib_width_le data.val _ predicted.symm
      have suffix :
          core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data ⟨offset⟩ =
            ok (some (data.drop offset)) := by
        change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨offset⟩ data = _
        unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
        rw [ite_eq_left within]
      obtain ⟨outcome, vifRun, vifPrediction⟩ := returned (vib_correct (data.drop offset))
      change ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from (data.drop offset) = ok outcome at vifRun
      have rem : (data.drop offset).val = data.val.drop
          (byteWidth (block.data_information_field.data, block.data_information_field_extension.map (·.val))) := by
        simp [Slice.drop, widthEq]
      rw [rem] at vifPrediction
      cases outcome <;> simp [suffix, vifRun, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok,
        rawView, raw, ← predicted, dibView, special, ← vifPrediction, vibView]

theorem error_exact (data : Slice U8) (error : DataRecordError) :
    raw data.val = .error error ↔ ProductionRecordHeaderTotal.rawHeader data = ok (.Err error) := by
  obtain ⟨result, ran, expected⟩ := returned (raw_correct data)
  cases result with
  | Err actual =>
    rw [ran] at *
    change ((Except.error actual : Except DataRecordError RawView) = raw data.val) at expected
    rw [← expected]
    constructor
    · intro same
      rw [Except.error.inj same]
    · intro same
      exact congrArg Except.error (core.result.Result.Err.inj (Result.ok_injective same))
  | Ok header =>
    rw [ran] at *
    rw [← expected]
    simp [rawView]

theorem dif_precedes_vif (data : List U8) (error : DataInformationError)
    (malformed : dib data = .error error) : raw data = .error (.DataInformationError error) := by
  simp [raw, malformed]

theorem mixed_error_priority (tail : List U8) (extensionError plaintextError : DataInformationError)
    (extensions : ProductionVifWire.extensionSpan tail = .error extensionError)
    (plaintext : ProductionVifWire.plaintextSpan tail = .error plaintextError) :
    vib (0xFC#u8 :: tail) = .error (if ProductionVifWire.plaintextFirst then plaintextError else extensionError) := by
  by_cases layout : ProductionVifWire.plaintextFirst <;>
    simp [vib, ProductionVifWire.mixedSpan, layout, extensions, plaintext, Except.map]

theorem missing_vif (data : List U8) (info : DibView) (parsed : dib data = .ok info)
    (ordinary : info.1.val % 16 ≠ 15) (atEnd : data.length = byteWidth info) :
    raw data = .error (.DataInformationError .DataTooShort) := by
  simp [raw, parsed, ordinary, ← atEnd, vib]

#print axioms vib_correct
#print axioms raw_correct
end ProductionRawDescriptorPrediction
