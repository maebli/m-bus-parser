import RecordSize

open Aeneas Aeneas.Std Result m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.value_information

namespace RecordAssembly

private theorem clone_option {α : Type} (inst : core.clone.Clone α)
    (copy : ∀ item, inst.clone item = ok item) (value : Option α) :
    core.option.Option.Insts.CoreCloneClone.clone inst value = ok value := by
  cases value <;> simp [core.option.Option.Insts.CoreCloneClone.clone, copy]

private theorem clone_dib (dib : DataInformationBlock) :
    DataInformationBlock.Insts.CoreCloneClone.clone dib = ok dib := by
  rcases dib with ⟨⟨byte⟩, extensions⟩
  have extensionsCopy := clone_option DataInformationFieldExtensions.Insts.CoreCloneClone
    (fun _ => by simp [DataInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]) extensions
  simp [DataInformationBlock.Insts.CoreCloneClone.clone, DataInformationField.Insts.CoreCloneClone.clone, extensionsCopy, lift]

private theorem clone_vib (vib : ValueInformationBlock) :
    ValueInformationBlock.Insts.CoreCloneClone.clone vib = ok vib := by
  rcases vib with ⟨⟨byte⟩, extensions, plaintext⟩
  have extensionsCopy := clone_option ValueInformationFieldExtensions.Insts.CoreCloneClone
    (fun _ => by simp [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]) extensions
  have plaintextCopy := clone_option PlainTextValueInformationExtension.Insts.CoreCloneClone
    (fun _ => by simp [PlainTextValueInformationExtension.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]) plaintext
  simp [ValueInformationBlock.Insts.CoreCloneClone.clone, ValueInformationField.Insts.CoreCloneClone.clone, extensionsCopy, plaintextCopy, lift]

private theorem clone_raw (raw : RawDataRecordHeader) :
    RawDataRecordHeader.Insts.CoreCloneClone.clone raw = ok raw := by
  rcases raw with ⟨dib, vib⟩
  have vibCopy := clone_option ValueInformationBlock.Insts.CoreCloneClone clone_vib vib
  simp [RawDataRecordHeader.Insts.CoreCloneClone.clone, clone_dib, vibCopy]

private theorem clone_dif (dif : DataInformation) :
    DataInformation.Insts.CoreCloneClone.clone dif = ok dif := by
  rcases dif with ⟨storage, tariff, device, functionField, coding, extension, size⟩
  have extensionCopy := clone_option DataInformationExtensionField.Insts.CoreCloneClone
    (fun item => by cases item; rfl) extension
  simp [DataInformation.Insts.CoreCloneClone.clone, FunctionField.Insts.CoreCloneClone.clone,
    DataFieldCoding.Insts.CoreCloneClone.clone, extensionCopy, lift]

private theorem clone_vif (vif : ValueInformation) :
    ValueInformation.Insts.CoreCloneClone.clone vif = ok vif := by
  cases vif
  simp [ValueInformation.Insts.CoreCloneClone.clone, ValueInformationFieldExtensions.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneShared.clone, lift]

private theorem clone_processed (processed : ProcessedDataRecordHeader) :
    ProcessedDataRecordHeader.Insts.CoreCloneClone.clone processed = ok processed := by
  rcases processed with ⟨dif, vif⟩
  have difCopy := clone_option DataInformation.Insts.CoreCloneClone clone_dif dif
  have vifCopy := clone_option ValueInformation.Insts.CoreCloneClone clone_vif vif
  simp [ProcessedDataRecordHeader.Insts.CoreCloneClone.clone, difCopy, vifCopy]

theorem assemble_correct (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (field : Data) (bytes : Slice U8) :
    DataRecord.assemble raw processed field bytes = ok ⟨⟨raw, processed⟩, field, bytes⟩ := by
  simp [DataRecord.assemble, clone_raw, clone_processed]

#print axioms assemble_correct

end RecordAssembly
