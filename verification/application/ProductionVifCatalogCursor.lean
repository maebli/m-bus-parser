import ProductionVifCatalogProof
import ProductionRecordRecoveryCoreOnWired

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open mbus_data data_record data_information variable_user_data value_information
open ProductionRecordIterator ProductionMetadataIterator ProductionRecordRecovery
open ProductionVifPrediction

namespace ProductionVifCatalog

def nonMain (raw : RawDataRecordHeader) : Prop :=
  ∀ block, raw.value_information_block = some block → block.value_information.data.val % 128 ≠ 125

private def existingRows : HeadRows := rows (fun _ _ => .Ok VifInfo.EMPTY)

private theorem heads_without_main (raw : RawDataRecordHeader) (other : nonMain raw)
    (block : ValueInformationBlock) (present : raw.value_information_block = some block) :
    HeadAt existingRows block := by
  unfold HeadAt existingRows
  exact field_exact _ _ _ _ fun main => (other block present main).elim

theorem yielded_without_main (state : DataRecords) (result : Option Item × DataRecords) (record : DataRecord)
    (observed : CursorOutcome state result) (selected : result.1 = some (.Ok record)) :
    RecordMetadataWith (fun raw header => nonMain raw →
      ProductionProcessedVifPrediction.observe (.Ok header) =
        ProductionProcessedVifPrediction.predict (rows (fun _ _ => .Ok VifInfo.EMPTY)) raw) state record := by
  obtain ⟨offset, padding, tail, source, skipped, shifted, dib, raw, semantic⟩ :=
    yielded_prediction existingRows state result record observed selected
  exact ⟨offset, padding, tail, source, skipped, shifted, dib, raw, fun other =>
    semantic (heads_without_main _ other)⟩

theorem error_without_main (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (normal : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (error : DataRecordError)
    (decoded : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (other : nonMain raw)
    (predicted : ProductionProcessedVifPrediction.predict (rows (fun _ _ => .Ok VifInfo.EMPTY)) raw = .Err error) :
    next state ⦃ StepResult state (.Err error) (state.data.drop state.offset).len ⦄ :=
  processed_error_from_prediction existingRows state inside normal raw error decoded
    (heads_without_main _ other) predicted

#print axioms yielded_without_main
#print axioms error_without_main

end ProductionVifCatalog
