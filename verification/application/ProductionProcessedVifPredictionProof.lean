import ProcessedMetadataOnRoot
import ProductionVifPredictionProof
import PrimaryHeadTotal

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionProcessedVifPrediction

open ProductionProcessedMetadataExact

abbrev Reading := Option DifReading × Option ProductionVifPrediction.View
abbrev Outcome := core.result.Result Reading DataRecordError

def observeReading (reading : HeaderReading) : Reading :=
  (reading.1, reading.2.map fun info => ⟨info.head_labels.val,
    ProductionVifPrediction.unitsOf info.head_units, info.orthogonal.val,
    info.decimal_scale_exponent.val, info.decimal_offset_exponent.val⟩)

def observe (result : core.result.Result ProcessedDataRecordHeader DataRecordError) : Outcome :=
  match ProductionProcessedMetadataExact.observe result with
  | .Err error => .Err error
  | .Ok reading => .Ok (observeReading reading)

def predict (rows : ProductionVifPrediction.HeadRows) (raw : RawDataRecordHeader) : Outcome :=
  let block := raw.data_information_block
  match raw.value_information_block with
  | none =>
    if block.data_information_field.data.val % 16 = 15 then
      match predictDif block with
      | .Err error => .Err (.DataInformationError error)
      | .Ok reading => .Ok (some reading, none)
    else .Ok (none, none)
  | some field =>
    match ProductionVifPrediction.predict rows field with
    | .error error => .Err (.DataInformationError error)
    | .ok value =>
      match predictDif block with
      | .Err error => .Err (.DataInformationError error)
      | .Ok reading =>
        let coding := ProductVifProof.calendarCoding field.value_information.data.val reading.2.2
        .Ok (some (reading.1, reading.2.1, coding), some value)

private theorem mapped (raw : RawDataRecordHeader) (rows : ProductionVifPrediction.HeadRows)
    (worker : ValueInformationBlock → VifOutcome)
    (exact : ∀ field, raw.value_information_block = some field →
      ProductionVifPrediction.observe (worker field) = ProductionVifPrediction.predict rows field)
    (returned : core.result.Result ProcessedDataRecordHeader DataRecordError)
    (checked : ProductionProcessedMetadataExact.observe returned =
      ProductionProcessedMetadataExact.predict raw worker) :
    observe returned = predict rows raw := by
  unfold observe
  rw [checked]
  cases present : raw.value_information_block with
  | none =>
    by_cases special : raw.data_information_block.data_information_field.data.val % 16 = 15
    · cases dif : predictDif raw.data_information_block <;>
        simp [ProductionProcessedMetadataExact.predict, predict, present, dif, special, observeReading]
    · simp [ProductionProcessedMetadataExact.predict, predict, present, special, observeReading]
  | some field =>
    simp only [ProductionProcessedMetadataExact.predict, predict, present]
    rw [← exact field present]
    cases worker field with
    | Err _ => rfl
    | Ok _ =>
      cases predictDif raw.data_information_block <;> rfl

theorem reached (input : Slice U8) (raw : RawDataRecordHeader)
    (parsed : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw))
    (rows : ProductionVifPrediction.HeadRows)
    (head : ∀ field, raw.value_information_block = some field → ProductionVifPrediction.HeadAt rows field) :
    ProductionProcessedHeader.process raw ⦃ result => observe result = predict rows raw ⦄ := by
  obtain ⟨worker, witness, checked⟩ := ProductionProcessedMetadataExact.reached input raw parsed
  have exact : ∀ field, raw.value_information_block = some field →
      ProductionVifPrediction.observe (worker field) = ProductionVifPrediction.predict rows field := by
    intro field hasVif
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
    have byteBound := (ProductionHeaderExtension.raw_extension_bounds input raw parsed).2 field hasVif
    have predicted := ProductionVifPrediction.exact rows
      (ProductionVifMetadataPath.prefix_exact (fun _ => rfl) copied)
      (ProductionVifMetadataPath.orthogonal_exact ProductionHeaderStd.split_exact option)
      ProductionHeaderStd.split_exact branch field (head field hasVif) (by
        intro extension present
        simpa [present, ProductionRawHeader.extSize] using byteBound)
    change ProductionProcessedHeader.values field ⦃ _ ⦄ at predicted
    rw [witness field hasVif, spec_ok] at predicted
    exact predicted
  exact spec_mono checked fun result => mapped raw rows worker exact result

def primaryRows : ProductionVifPrediction.HeadRows :=
  fun byte _ _ => ProductionPrimaryVif.expectedPrimary byte

def PrimaryAt (block : ValueInformationBlock) : Prop :=
  block.value_information.data.val % 128 ≤ 123 ∧ block.value_information.data.val ≠ 251

theorem primary_head (block : ValueInformationBlock) (covered : PrimaryAt block) :
    ProductionVifPrediction.HeadAt primaryRows block := by
  obtain ⟨⟨byte⟩, extensions, text⟩ := block
  exact ProductionPrimaryVif.head_eq_expected byte _ _ covered.1 covered.2

theorem reached_primary (input : Slice U8) (raw : RawDataRecordHeader)
    (parsed : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw))
    (covered : ∀ field, raw.value_information_block = some field → PrimaryAt field) :
    ProductionProcessedHeader.process raw ⦃ result =>
      observe result = predict primaryRows raw ⦄ :=
  reached input raw parsed primaryRows fun field present => primary_head field (covered field present)

#print axioms reached_primary
#print axioms reached

end ProductionProcessedVifPrediction
