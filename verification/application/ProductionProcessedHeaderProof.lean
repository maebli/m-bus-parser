import DifOnMetadata
import CalendarOnMetadata

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionProcessedHeader

noncomputable abbrev process :=
  ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

noncomputable abbrev values :=
  ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from

def ValueMetadataReturns : Prop := ∀ vib, ∃ result, values vib = ok result

def adjusted (vib : ValueInformationBlock) (data : DataInformation) : DataInformation :=
  { data with data_field_coding := ProductVifProof.calendarCoding vib.value_information.data.val data.data_field_coding }

private theorem special_exact (field : DataInformationField) :
    field.is_special_function = ok (decide (field.data.val % 16 = 15)) := by
  rcases field with ⟨⟨⟨raw⟩⟩⟩
  change Fin 256 at raw
  fin_cases raw <;> simp only [DataInformationField.is_special_function, lift, bind_ok] <;> rfl

theorem without_value (raw : RawDataRecordHeader) (missing : raw.value_information_block = none)
    (ordinary : raw.data_information_block.data_information_field.data.val % 16 ≠ 15) :
    process raw = ok (.Ok ⟨none, none⟩) := by
  simp [process, ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from,
    missing, special_exact, ordinary]

theorem special_without_value (raw : RawDataRecordHeader) (missing : raw.value_information_block = none)
    (special : raw.data_information_block.data_information_field.data.val % 16 = 15) :
    process raw = (do
      let result ← ProductionDifMetadata.convert raw.data_information_block
      match result with
      | .Ok dif => ok (.Ok ⟨some dif, none⟩)
      | .Err error => ok (.Err (.DataInformationError error))) := by
  simp [process, ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from,
    missing, special_exact, special]
  congr 1
  funext result
  cases result <;>
    simp [core.option.Option.as_ref, core.option.Option.map_or,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]

theorem value_error (raw : RawDataRecordHeader) (vib : ValueInformationBlock)
    (present : raw.value_information_block = some vib) (error : DataInformationError)
    (decoded : values vib = ok (.Err error)) :
    process raw = ok (.Err (.DataInformationError error)) := by
  simp [process, ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from,
    present, decoded, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    DataRecordError.Insts.CoreConvertFromDataInformationError.from]

theorem with_value (raw : RawDataRecordHeader) (vib : ValueInformationBlock)
    (present : raw.value_information_block = some vib) (value : ValueInformation)
    (decoded : values vib = ok (.Ok value)) :
    process raw = (do
      let result ← ProductionDifMetadata.convert raw.data_information_block
      match result with
      | .Ok dif => ok (.Ok ⟨some (adjusted vib dif), some value⟩)
      | .Err error => ok (.Err (.DataInformationError error))) := by
  simp [process, ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from,
    present, decoded, core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext result
  cases result <;>
    simp [core.option.Option.as_ref, core.option.Option.map_or,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from, adjusted,
      data_record.TryFromProcessedDataRecordHeaderShared0RawDataRecordHeaderDataRecordError.try_from.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ValueInformationBlockDataFieldCoding.call_once,
      ProductVifProof.calendar_coding_exact]

private theorem dif_returns (first : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (block : DataInformationBlock) : ∃ result, ProductionDifMetadata.convert block = ok result := by
  have checked := ProductionDifMetadata.decoded first empty block
  generalize run : ProductionDifMetadata.convert block = outcome at checked ⊢
  cases outcome with
  | ret outcome => exact ⟨outcome, rfl⟩
  | vis e k => exact False.elim ((spec_vis e k).mp checked)
  | div => exact False.elim (spec_div.mp checked)

theorem returns_for (first : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (raw : RawDataRecordHeader)
    (valueReturns : ∀ vib, raw.value_information_block = some vib → ∃ result, values vib = ok result) :
    ∃ result, process raw = ok result := by
  cases wire : raw.value_information_block with
  | none =>
    by_cases special : raw.data_information_block.data_information_field.data.val % 16 = 15
    · obtain ⟨dif, decoded⟩ := dif_returns first empty raw.data_information_block
      rw [special_without_value raw wire special, decoded, bind_ok]
      cases dif <;> exact ⟨_, rfl⟩
    · exact ⟨_, without_value raw wire special⟩
  | some vib =>
    obtain ⟨value, decoded⟩ := valueReturns vib wire
    cases value with
    | Err error => exact ⟨_, value_error raw vib wire error decoded⟩
    | Ok value =>
      obtain ⟨dif, decodedDif⟩ := dif_returns first empty raw.data_information_block
      rw [with_value raw vib wire value decoded, decodedDif, bind_ok]
      cases dif <;> exact ⟨_, rfl⟩

theorem returns (first : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (valueReturns : ValueMetadataReturns) (raw : RawDataRecordHeader) :
    ∃ result, process raw = ok result :=
  returns_for first empty raw (fun vib _ => valueReturns vib)

#print axioms returns_for
#print axioms without_value
#print axioms special_without_value
#print axioms value_error
#print axioms with_value
#print axioms returns

end ProductionProcessedHeader
