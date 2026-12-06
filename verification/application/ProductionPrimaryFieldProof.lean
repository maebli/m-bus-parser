import ProductionSignedSampleProof
import ProductionRecordFieldResultProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader

namespace ProductionSignedRecord

theorem primary_field (input : Slice U8) (order : Bool) (difByte code : U8)
    (coding : DataFieldCoding) (payload : List U8)
    (wire : input.val = difByte :: code :: payload) (eligible : Eligible code)
    (noExtension : difByte.val < 128) (ordinary : difByte.val % 16 ≠ 15)
    (codingExact : (ProductionDifMetadata.metadata difByte (ProductionDifMetadata.baseStorage difByte)
      0#u64 0#u64 (ProductionDifMetadata.baseExtension difByte) 1#usize).data_field_coding = coding)
    (field : core.result.Result Data DataRecordError)
    (returned : coding.parse_with_order (input.drop 2#usize) order = ok field) :
    ∃ metadata value, values (primaryVib code) = ok (.Ok value) ∧
      metadata.value_information = some value ∧ DataRecord.parse input order 0#usize =
      ProductionWholeFieldRecord.fieldResult input order (rawFor difByte code) metadata coding 2#usize field := by
  let raw := rawFor difByte code
  let vib := primaryVib code
  let dif := ProductionDifMetadata.metadata difByte (ProductionDifMetadata.baseStorage difByte)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension difByte) 1#usize
  let adjustedDif := adjusted vib dif
  have placed : adjustedDif.data_field_coding = coding := by
    simpa [adjustedDif, adjusted, vib, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2, dif]
      using codingExact
  obtain ⟨metadata, valueParsed⟩ := primary_returns code eligible
  have fits : (2#usize).val ≤ input.val.length := by simp [wire]
  have parsed := ProductionWholeFieldRecord.parse_with_field input order 0#usize 2#usize
    raw vib metadata dif (raw_primary input difByte code payload wire eligible noExtension ordinary)
    rfl valueParsed (ProductionDifMetadata.without_extension _) (primary_size _ _) fits field
    (by change adjustedDif.data_field_coding.parse_with_order _ _ = _; rw [placed]; exact returned)
  change DataRecord.parse input order 0#usize =
    ProductionWholeFieldRecord.fieldResult input order raw ⟨some adjustedDif, some metadata⟩
      adjustedDif.data_field_coding 2#usize field at parsed
  rw [placed] at parsed
  exact ⟨_, metadata, valueParsed, rfl, parsed⟩

theorem first_ordinary (input : Slice U8) (order : Bool) (dif code : U8) (payload : List U8)
    (wire : input.val = dif :: code :: payload) (ordinary : dif.val % 16 ≠ 15)
    (item : Item) (count : Usize) (returned : DataRecord.parse input order 0#usize = ok (item, count)) :
    next ⟨0#usize, input, order⟩ ⦃ StepResult ⟨0#usize, input, order⟩ item count ⦄ := by
  let state : DataRecords := ⟨0#usize, input, order⟩
  have base : state.data.drop state.offset = input := by apply Slice.ext; simp [state, Slice.drop]
  have inside : state.offset.val < state.data.val.length := by simp [state, wire]
  have valid : state.data.val[state.offset.val].val % 16 ≠ 15 := by simpa [state, wire] using ordinary
  exact ordinary_forwards state inside valid item count (by simpa only [base] using returned)

end ProductionSignedRecord
