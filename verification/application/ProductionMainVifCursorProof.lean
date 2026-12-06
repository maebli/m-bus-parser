import ProductionMainVifPredictionProof
import CatalogCursor

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open mbus_data data_record data_information variable_user_data value_information
open ProductionRecordIterator ProductionMetadataIterator ProductionRecordRecovery

namespace ProductionMainVif

def ReturnedMetadata (state : DataRecords) (record : DataRecord) : Prop :=
  RecordMetadataWith (fun raw header => ProductionProcessedVifPrediction.observe (.Ok header) =
    ProductionProcessedVifPrediction.predict allRows raw) state record

theorem yielded_all (state : DataRecords) (result : Option Item × DataRecords) (record : DataRecord)
    (observed : CursorOutcome state result) (selected : result.1 = some (.Ok record)) :
    ReturnedMetadata state record := by
  obtain ⟨offset, padding, tail, source, skipped, shifted, dib, raw, semantic⟩ :=
    yielded_prediction allRows state result record observed selected
  exact ⟨offset, padding, tail, source, skipped, shifted, dib, raw,
    semantic (fun field _ => all_head_at field)⟩

theorem error_all (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (normal : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (error : DataRecordError)
    (decoded : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (predicted : ProductionProcessedVifPrediction.predict allRows raw = .Err error) :
    next state ⦃ StepResult state (.Err error) (state.data.drop state.offset).len ⦄ :=
  processed_error_from_prediction allRows state inside normal raw error decoded
    (fun field _ => all_head_at field) predicted

theorem every_offset (extent : ∀ kind, ProductionWiredFieldExtent.CodingExtent kind) (state : DataRecords) :
    next state ⦃ result => CursorOutcome state result ∧
      ∀ record, result.1 = some (.Ok record) → ReturnedMetadata state record ⦄ :=
  spec_mono (ProductionRecordRecovery.every_offset extent state)
    (fun result outcome => ⟨outcome, fun record selected => yielded_all state result record outcome selected⟩)

#print axioms yielded_all
#print axioms error_all
#print axioms every_offset

end ProductionMainVif
