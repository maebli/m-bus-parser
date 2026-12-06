import ProductionRecordHeaderTotalProof
import TrustedSizeOnRootRecords

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionProcessedMetadataExact

abbrev DifReading := ProductionDifMetadata.Reading
abbrev VifOutcome := core.result.Result ValueInformation DataInformationError
abbrev HeaderReading := Option DifReading × Option ValueInformation
abbrev HeaderOutcome := core.result.Result HeaderReading DataRecordError

def predictDif (block : DataInformationBlock) : core.result.Result DifReading DataInformationError :=
  let byte := block.data_information_field.data
  let extensions := (block.data_information_field_extension.map (·.val)).getD []
  ProductionDifMetadata.withDif byte
    (ProductionDifeScan.scan extensions 0
      (ProductionDifeScan.fields (ProductionDifMetadata.baseStorage byte) 0#u64 0#u64
        (ProductionDifMetadata.baseExtension byte) 1#usize))

def observe (outcome : core.result.Result ProcessedDataRecordHeader DataRecordError) : HeaderOutcome :=
  match outcome with
  | .Err error => .Err error
  | .Ok header => .Ok (header.data_information.bind fun dif =>
      match ProductionDifMetadata.observeRecord (.Ok dif) with
      | .Ok reading => some reading
      | .Err _ => none, header.value_information)

def predict (raw : RawDataRecordHeader) (vif : ValueInformationBlock → VifOutcome) : HeaderOutcome :=
  let block := raw.data_information_block
  match raw.value_information_block with
  | none =>
    if block.data_information_field.data.val % 16 = 15 then
      match predictDif block with
      | .Err error => .Err (.DataInformationError error)
      | .Ok reading => .Ok (some reading, none)
    else .Ok (none, none)
  | some field =>
    match vif field with
    | .Err error => .Err (.DataInformationError error)
    | .Ok value =>
      match predictDif block with
      | .Err error => .Err (.DataInformationError error)
      | .Ok reading =>
        let coding := ProductVifProof.calendarCoding field.value_information.data.val reading.2.2
        .Ok (some (reading.1, reading.2.1, coding), some value)

private theorem split_agrees : ProductionDifeScan.SliceFirst := by
  intro bytes
  rw [ProductionHeaderStd.split_exact]
  cases wire : bytes.val <;> simp [spec_ok, wire]

theorem dif_exact (block : DataInformationBlock) :
    ProductionDifMetadata.convert block ⦃ result =>
      ProductionDifMetadata.observeRecord result = predictDif block ⦄ :=
  ProductionDifMetadata.decoded split_agrees (TrustedProductionFieldSize.option_residual_correct _ none) block

theorem processed_exact (raw : RawDataRecordHeader) (vif : ValueInformationBlock → VifOutcome)
    (vifExact : ∀ field, raw.value_information_block = some field → ProductionProcessedHeader.values field = ok (vif field)) :
    ProductionProcessedHeader.process raw ⦃ result => observe result = predict raw vif ⦄ := by
  cases hasVif : raw.value_information_block with
  | none =>
    by_cases special : raw.data_information_block.data_information_field.data.val % 16 = 15
    · rw [ProductionProcessedHeader.special_without_value raw hasVif special]
      apply spec_bind (dif_exact raw.data_information_block)
      intro dif exactDif
      cases dif <;> simp [spec_ok, observe, predict, hasVif, special, ← exactDif, ProductionDifMetadata.observeRecord]
    · rw [ProductionProcessedHeader.without_value raw hasVif special]
      simp [spec_ok, observe, predict, hasVif, special]
  | some field =>
    cases decoded : vif field with
    | Err error =>
      rw [ProductionProcessedHeader.value_error raw field hasVif error (by rw [← decoded]; exact vifExact field hasVif)]
      simp [spec_ok, observe, predict, hasVif, decoded]
    | Ok value =>
      rw [ProductionProcessedHeader.with_value raw field hasVif value (by rw [← decoded]; exact vifExact field hasVif)]
      apply spec_bind (dif_exact raw.data_information_block)
      intro dif exactDif
      cases dif <;> simp [spec_ok, observe, predict, hasVif, decoded, ← exactDif,
        ProductionDifMetadata.observeRecord, ProductionProcessedHeader.adjusted]

def VifWitness (raw : RawDataRecordHeader) (vif : ValueInformationBlock → VifOutcome) : Prop :=
  ∀ field, raw.value_information_block = some field → ProductionProcessedHeader.values field = ok (vif field)

theorem dib_reached (input : Slice U8) (raw : RawDataRecordHeader)
    (returned : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw)) :
    ProductionDib.headerAgrees 10 input.val (.Ok raw.data_information_block) := by
  have checked := ProductionDib.header_correct input (split_agrees input) ProductionHeaderStd.dife_count_exact
  have dib : ProductionDib.parse input = ok (.Ok raw.data_information_block) :=
    (ProductionHeaderExtension.raw_dif_and_extension_bounds input raw returned).1
  rwa [dib, spec_ok] at checked

theorem reached (input : Slice U8) (raw : RawDataRecordHeader)
    (parsed : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw)) :
    ∃ vif, VifWitness raw vif ∧
      ProductionProcessedHeader.process raw ⦃ result => observe result = predict raw vif ⦄ := by
  cases present : raw.value_information_block with
  | none =>
    let vif : ValueInformationBlock → VifOutcome := fun _ => .Err .InvalidValueInformation
    have witness : VifWitness raw vif := by simp [VifWitness, present]
    exact ⟨vif, witness, processed_exact raw vif witness⟩
  | some field =>
    have copied : ProductionVifMetadataPath.CopiedLaw := by intro item; cases item <;> rfl
    have option : ProductionVifMetadataPath.OptionTryLaw := by
      constructor
      · intro item
        cases item <;> rfl
      · exact TrustedProductionFieldSize.option_residual_correct _ none
    have branch : ProductionNonmetricRows.OptionBranchLaw := by
      constructor
      · intro item
        cases item <;> rfl
      · exact TrustedProductionFieldSize.option_residual_correct _ none
    obtain ⟨value, returned⟩ := ProductionVifHead.metadata_with_head (fun _ => rfl) copied
      ProductionHeaderStd.split_exact option branch field (by
        intro ext extPresent
        simpa [extPresent, ProductionRawHeader.extSize] using
          (ProductionHeaderExtension.raw_extension_bounds input raw parsed).2 field present)
    have witness : VifWitness raw (fun _ => value) := by
      intro other observed
      rw [present] at observed
      obtain rfl := Option.some.inj observed
      exact returned
    exact ⟨_, witness, processed_exact raw _ witness⟩

def CursorMetadata (state : DataRecords) : Prop :=
  ∀ raw, ProductionRecordHeaderTotal.rawHeader (state.data.drop state.offset) = ok (.Ok raw) →
    ProductionDib.headerAgrees 10 (state.data.val.drop state.offset.val) (.Ok raw.data_information_block) ∧
    ∃ vif, VifWitness raw vif ∧
      ProductionProcessedHeader.process raw ⦃ result => observe result = predict raw vif ⦄

theorem at_cursor (state : DataRecords) : CursorMetadata state := by
  intro raw returned
  refine ⟨?_, reached (state.data.drop state.offset) raw returned⟩
  simpa [Slice.drop] using dib_reached (state.data.drop state.offset) raw returned

#print axioms processed_exact
#print axioms reached
#print axioms at_cursor

end ProductionProcessedMetadataExact
