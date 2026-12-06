import RecordMetadataIterator

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information

namespace ProductionRecordRelabel

theorem nontext (field : Data) (header : ProcessedDataRecordHeader) (order : Bool)
    (notText : ∀ text, field.value ≠ some (.Text text)) :
    DataRecord.proof_relabel_data field header order = ok field := by
  cases value : field.value with
  | none => simp [DataRecord.proof_relabel_data, value]
  | some result =>
    cases result <;> simp [DataRecord.proof_relabel_data, value]
    exact (notText _ value).elim

theorem text_without_metadata (text : TextUnit) (size : Usize)
    (header : ProcessedDataRecordHeader) (order : Bool)
    (absent : header.value_information = none) :
    DataRecord.proof_relabel_data ⟨some (.Text text), size⟩ header order =
      ok ⟨some (.Text text), size⟩ := by
  simp [DataRecord.proof_relabel_data, absent, core.option.Option.as_ref, core.option.Option.is_some_and]

theorem text_with_metadata (text : TextUnit) (size : Usize)
    (header : ProcessedDataRecordHeader) (order : Bool) (metadata : ValueInformation)
    (present : header.value_information = some metadata) (inverse : Bool)
    (label : metadata.has_label .InverseCompactProfile = ok inverse) :
    DataRecord.proof_relabel_data ⟨some (.Text text), size⟩ header order =
      ok ⟨some (if inverse then .InverseCompactProfile ⟨text.bytes, order⟩ else .Text text), size⟩ := by
  cases inverse <;>
    simp [DataRecord.proof_relabel_data, present, core.option.Option.as_ref, core.option.Option.is_some_and,
      DataRecord.proof_relabel_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ValueInformationBool.call_once, label]

#print axioms nontext
#print axioms text_with_metadata

end ProductionRecordRelabel
