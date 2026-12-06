import ProductionProcessedRecordProof
import ProcessedOnRecordMetadata
import EllEncryptionOnIterator

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionMetadataIterator
open ProductionRecordIterator ProductionProcessedHeader

noncomputable def linkEncrypted (link : Option extended_link_layer.ExtendedLinkLayer) : Result Bool :=
  match link with
  | none => ok false
  | some ell => ell.is_encrypted

noncomputable def selection (block : UserDataBlock) : Result (Option DataRecords) := do
  match block with
  | .VariableDataStructureWithLongTplHeader _ _ header bytes =>
    let encrypted ← header.is_encrypted
    if encrypted then ok none else ok (some ⟨0#usize, bytes, header.lsb_order⟩)
  | .VariableDataStructureWithShortTplHeader link _ header bytes =>
    let linkFlag ← linkEncrypted link
    if linkFlag then ok none
    else
      let transportFlag ← header.is_encrypted
      if transportFlag then ok none else ok (some ⟨0#usize, bytes, false⟩)
  | .VariableDataStructureWithoutTplHeader _ bytes => ok (some ⟨0#usize, bytes, false⟩)
  | _ => ok none

theorem selects_records (block : UserDataBlock) : block.data_records = selection block := by
  cases block <;> simp [UserDataBlock.data_records, selection, linkEncrypted, plain_constructor]
  congr 1

theorem link_encryption_exact (link : Option extended_link_layer.ExtendedLinkLayer) :
    linkEncrypted link = ok ((link.map RootRecordSelection.ellEncrypted).getD false) := by
  cases link with
  | none => rfl
  | some ell => exact RootRecordSelection.ell_exact ell

theorem short_link_encrypted (ell : extended_link_layer.ExtendedLinkLayer)
    (authentication : Option (Slice U8)) (header : ShortTplHeader) (bytes : Slice U8)
    (encrypted : ell.is_encrypted = ok true) :
    (UserDataBlock.VariableDataStructureWithShortTplHeader (some ell) authentication header bytes).data_records =
      ok none := by
  rw [selects_records]
  simp [selection, linkEncrypted, encrypted]

theorem short_link_clear (link : Option extended_link_layer.ExtendedLinkLayer)
    (authentication : Option (Slice U8)) (header : ShortTplHeader) (bytes : Slice U8)
    (clear : linkEncrypted link = ok false) (encrypted : Bool)
    (transport : header.is_encrypted = ok encrypted) :
    (UserDataBlock.VariableDataStructureWithShortTplHeader link authentication header bytes).data_records =
      ok (if encrypted then none else some ⟨0#usize, bytes, false⟩) := by
  rw [selects_records]
  cases encrypted <;> simp [selection, clear, transport]

theorem short_link_cipher_bits (ell : extended_link_layer.ExtendedLinkLayer)
    (authentication : Option (Slice U8)) (header : ShortTplHeader) (bytes : Slice U8)
    (encrypted : RootRecordSelection.ellEncrypted ell = true) :
    (UserDataBlock.VariableDataStructureWithShortTplHeader (some ell) authentication header bytes).data_records =
      ok none :=
  short_link_encrypted ell authentication header bytes (by rw [RootRecordSelection.ell_exact, encrypted])

#print axioms link_encryption_exact
#print axioms short_link_cipher_bits
#print axioms short_link_encrypted
#print axioms short_link_clear

theorem value_metadata_error (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (error : DataInformationError)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (rejected : values vib = ok (.Err error)) :
    next state ⦃ StepResult state (.Err (.DataInformationError error)) (state.data.drop state.offset).len ⦄ := by
  have processed := value_error raw vib present error rejected
  have parsed := ProductionConsumption.processed_error (state.data.drop state.offset) state.msb_first
    0#usize raw (.DataInformationError error) header processed
  exact error_recovery state inside ordinary _ _ parsed

theorem dif_metadata_error (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (value : ValueInformation)
    (error : DataInformationError)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (decoded : values vib = ok (.Ok value))
    (rejected : ProductionDifMetadata.convert raw.data_information_block = ok (.Err error)) :
    next state ⦃ StepResult state (.Err (.DataInformationError error)) (state.data.drop state.offset).len ⦄ := by
  have processed : process raw = ok (.Err (.DataInformationError error)) := by
    rw [with_value raw vib present value decoded, rejected, bind_ok]
  have parsed := ProductionConsumption.processed_error (state.data.drop state.offset) state.msb_first
    0#usize raw (.DataInformationError error) header processed
  exact error_recovery state inside ordinary _ _ parsed

noncomputable def readFirst (block : UserDataBlock) : Result (Option (Option Item × DataRecords)) := do
  let records ← block.data_records
  match records with
  | none => ok none
  | some state =>
    let entry ← next state
    ok (some entry)

theorem read_first (block : UserDataBlock) (state : DataRecords)
    (selected : selection block = ok (some state)) (post : Option Item × DataRecords → Prop)
    (step : next state ⦃ post ⦄) :
    readFirst block ⦃ result => ∃ entry, result = some entry ∧ post entry ⦄ := by
  unfold readFirst
  rw [selects_records, selected, bind_ok]
  apply spec_bind step
  intro entry checked
  exact (spec_ok _).mpr ⟨entry, rfl, checked⟩

theorem read_first_none (block : UserDataBlock) (selected : selection block = ok none) :
    readFirst block = ok none := by
  simp [readFirst, selects_records, selected]

theorem read_first_short_cipher_bits (ell : extended_link_layer.ExtendedLinkLayer)
    (authentication : Option (Slice U8)) (header : ShortTplHeader) (bytes : Slice U8)
    (encrypted : RootRecordSelection.ellEncrypted ell = true) :
    readFirst (.VariableDataStructureWithShortTplHeader (some ell) authentication header bytes) =
      ok none := by
  apply read_first_none
  rw [← selects_records]
  exact short_link_cipher_bits ell authentication header bytes encrypted

#print axioms read_first_short_cipher_bits

theorem read_first_value_error (block : UserDataBlock) (state : DataRecords)
    (selected : selection block = ok (some state))
    (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (vib : ValueInformationBlock) (error : DataInformationError)
    (header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (rejected : values vib = ok (.Err error)) :
    readFirst block ⦃ result => ∃ entry, result = some entry ∧
      StepResult state (.Err (.DataInformationError error)) (state.data.drop state.offset).len entry ⦄ :=
  read_first block state selected _ (value_metadata_error state inside ordinary raw vib error header present rejected)

#print axioms selects_records
#print axioms value_metadata_error
#print axioms dif_metadata_error

end ProductionMetadataIterator
