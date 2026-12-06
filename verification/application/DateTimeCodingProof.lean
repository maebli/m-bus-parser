import DateTimeCoding

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information

namespace DateTimeCodingProof

def expected (vif : U8) (coding : DataFieldCoding) : DataFieldCoding :=
  if vif.val % 128 = 0x6C then .DateTypeG
  else if vif.val % 128 = 0x6D then
    match coding with
    | .Integer24Bit => .DateTimeTypeJ
    | .Integer48Bit => .DateTimeTypeI
    | _ => .DateTimeTypeF
  else coding

theorem date_time_coding_correct (vif : U8) (coding : DataFieldCoding) :
    date_time_coding vif coding = ok (expected vif coding) := by
  unfold date_time_coding expected
  simp only [lift, bind_ok]
  have mask : (vif &&& 127#u8).val = vif.val % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod vif.val 7
  rw [← mask]
  split
  · rename_i _ matched
    rw [matched]
    rfl
  · rename_i _ matched
    rw [matched]
    change _ = ok (if (109 : Nat) = 108 then _ else if (109 : Nat) = 109 then _ else _)
    cases coding <;> simp [DataFieldCoding.Insts.CoreCmpPartialEqDataFieldCoding.eq,
      DataFieldCoding.read_discriminant]
  · rename_i _ noDate noTime
    have noDateVal : (vif &&& 127#u8).val ≠ 108 :=
      fun eq => noDate (UScalar.eq_of_val_eq eq)
    have noTimeVal : (vif &&& 127#u8).val ≠ 109 :=
      fun eq => noTime (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right noDateVal, ite_eq_right noTimeVal]

noncomputable abbrev processHeader :=
  ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

noncomputable abbrev decodeDif :=
  DataInformation.Insts.CoreConvertTryFromShared0DataInformationBlockDataInformationError.try_from

noncomputable abbrev decodeVif :=
  value_information.ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from

theorem processed_header_with_vif (raw : RawDataRecordHeader)
    (vib : value_information.ValueInformationBlock) (dif : DataInformation)
    (vif : value_information.ValueInformation)
    (present : raw.value_information_block = some vib)
    (decodedDif : decodeDif raw.data_information_block = ok (.Ok dif))
    (decodedVif : decodeVif vib = ok (.Ok vif)) :
    processHeader raw = ok (.Ok ⟨
      some { dif with data_field_coding := expected vib.value_information.data dif.data_field_coding },
      some vif⟩) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [decodeDif] at decodedDif
  simp [decodeVif] at decodedVif
  simp [present, decodedDif, decodedVif, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.as_ref, core.option.Option.map_or,
    TryFromProcessedDataRecordHeaderShared0RawDataRecordHeaderDataRecordError.try_from.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ValueInformationBlockDataFieldCoding.call_once,
    date_time_coding_correct]

private theorem classifies_special (field : DataInformationField) :
    field.is_special_function = ok (decide (field.data.val % 16 = 15)) := by
  have mask : field.data.val &&& 15 = field.data.val % 16 :=
    Nat.and_two_pow_sub_one_eq_mod _ 4
  simp [DataInformationField.is_special_function, lift]
  constructor
  · intro same
    simpa [mask] using congrArg UScalar.val same
  · intro same
    apply UScalar.eq_of_val_eq
    simpa [mask] using same

theorem processed_header_without_vif (raw : RawDataRecordHeader) (dif : DataInformation)
    (absent : raw.value_information_block = none)
    (special : raw.data_information_block.data_information_field.data.val % 16 = 15)
    (decodedDif : decodeDif raw.data_information_block = ok (.Ok dif)) :
    processHeader raw = ok (.Ok ⟨some dif, none⟩) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [decodeDif] at decodedDif
  simp [absent, classifies_special, special, decodedDif,
    core.option.Option.as_ref, core.option.Option.map_or]

theorem processed_header_without_vif_or_special (raw : RawDataRecordHeader)
    (absent : raw.value_information_block = none)
    (ordinary : raw.data_information_block.data_information_field.data.val % 16 ≠ 15) :
    processHeader raw = ok (.Ok ⟨none, none⟩) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [absent, classifies_special, ordinary]

theorem processed_header_vif_error (raw : RawDataRecordHeader)
    (vib : value_information.ValueInformationBlock) (error : DataInformationError)
    (present : raw.value_information_block = some vib)
    (decodedVif : decodeVif vib = ok (.Err error)) :
    processHeader raw = ok (.Err (.DataInformationError error)) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [decodeVif] at decodedVif
  simp [present, decodedVif, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.IntoFrom.into, variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from]

theorem processed_header_dif_error_with_vif (raw : RawDataRecordHeader)
    (vib : value_information.ValueInformationBlock) (vif : value_information.ValueInformation)
    (error : DataInformationError) (present : raw.value_information_block = some vib)
    (decodedVif : decodeVif vib = ok (.Ok vif))
    (decodedDif : decodeDif raw.data_information_block = ok (.Err error)) :
    processHeader raw = ok (.Err (.DataInformationError error)) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [decodeDif] at decodedDif
  simp [decodeVif] at decodedVif
  simp [present, decodedVif, decodedDif, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.IntoFrom.into, variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from]

theorem processed_header_dif_error_without_vif (raw : RawDataRecordHeader)
    (error : DataInformationError) (absent : raw.value_information_block = none)
    (special : raw.data_information_block.data_information_field.data.val % 16 = 15)
    (decodedDif : decodeDif raw.data_information_block = ok (.Err error)) :
    processHeader raw = ok (.Err (.DataInformationError error)) := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from
  simp [decodeDif] at decodedDif
  simp [absent, classifies_special, special, decodedDif,
    core.convert.IntoFrom.into, variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from]

def MetadataReturns (raw : RawDataRecordHeader) : Prop :=
  match raw.value_information_block with
  | none =>
    raw.data_information_block.data_information_field.data.val % 16 = 15 →
      ∃ result, decodeDif raw.data_information_block = ok result
  | some vib =>
    ∃ result, decodeVif vib = ok result ∧
      match result with
      | .Err _ => True
      | .Ok _ => ∃ result, decodeDif raw.data_information_block = ok result

theorem processed_header_exists (raw : RawDataRecordHeader) (stages : MetadataReturns raw) :
    ∃ result, processHeader raw = ok result := by
  cases present : raw.value_information_block with
  | none =>
    simp only [MetadataReturns, present] at stages
    by_cases special : raw.data_information_block.data_information_field.data.val % 16 = 15
    · obtain ⟨result, decoded⟩ := stages special
      cases result with
      | Ok dif => exact ⟨_, processed_header_without_vif raw dif present special decoded⟩
      | Err error => exact ⟨_, processed_header_dif_error_without_vif raw error present special decoded⟩
    · exact ⟨_, processed_header_without_vif_or_special raw present special⟩
  | some vib =>
    simp only [MetadataReturns, present] at stages
    obtain ⟨result, decoded, next⟩ := stages
    cases result with
    | Err error => exact ⟨_, processed_header_vif_error raw vib error present decoded⟩
    | Ok vif =>
      obtain ⟨result, decodedDif⟩ := next
      cases result with
      | Ok dif => exact ⟨_, processed_header_with_vif raw vib dif vif present decodedDif decoded⟩
      | Err error => exact ⟨_, processed_header_dif_error_with_vif raw vib vif error present decoded decodedDif⟩

theorem metadata_of_processed_header (raw : RawDataRecordHeader)
    (result : core.result.Result ProcessedDataRecordHeader variable_user_data.DataRecordError)
    (returned : processHeader raw = ok result) : MetadataReturns raw := by
  unfold processHeader ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from at returned
  cases present : raw.value_information_block with
  | none =>
    simp only [MetadataReturns, present]
    intro special
    cases dif : decodeDif raw.data_information_block <;>
      simp_all [decodeDif, classifies_special]
  | some vib =>
    simp only [MetadataReturns, present]
    cases vif : decodeVif vib with
    | vis effect continuation => simp [present, decodeVif] at vif returned; simp [vif] at returned
    | div => simp [present, decodeVif] at vif returned; simp [vif] at returned
    | ret decodedVif =>
      refine ⟨decodedVif, rfl, ?_⟩
      cases decodedVif with
      | Err _ => trivial
      | Ok _ =>
        cases dif : decodeDif raw.data_information_block <;>
          simp_all [decodeDif, decodeVif, core.result.Result.Insts.CoreOpsTry.branch]

#print axioms metadata_of_processed_header
#print axioms processed_header_exists
#print axioms date_time_coding_correct
#print axioms processed_header_with_vif
#print axioms processed_header_without_vif
#print axioms processed_header_without_vif_or_special
#print axioms processed_header_vif_error
#print axioms processed_header_dif_error_with_vif
#print axioms processed_header_dif_error_without_vif

end DateTimeCodingProof
