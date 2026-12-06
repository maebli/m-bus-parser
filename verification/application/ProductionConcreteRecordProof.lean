import WholeFieldRecord
import AssemblyOnRecordMetadata
import RecordRelabelProof
import PrimaryOnNumeric
import VifOnNumeric

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader

namespace ProductionConcreteRecord

def byteDib : DataInformationBlock := ⟨⟨0x01#u8⟩, none⟩
def primaryVib (code : U8) : ValueInformationBlock := ⟨⟨code⟩, none, none⟩
def primaryRaw (code : U8) : RawDataRecordHeader := ⟨byteDib, some (primaryVib code)⟩

def byteDif : DataInformation :=
  ProductionDifMetadata.metadata 0x01#u8 (ProductionDifMetadata.baseStorage 0x01#u8)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension 0x01#u8) 1#usize

def Eligible (code : U8) : Prop :=
  code.val < 128 ∧ ProductionPrimaryVif.admits code ∧
    code.val % 128 ≠ 0x6C ∧ code.val % 128 ≠ 0x6D

def numberOf (byte : U8) : Float := byte.bv.toInt.toInt64.toFloat

private theorem byte_coding (code : U8) (eligible : Eligible code) :
    (adjusted (primaryVib code) byteDif).data_field_coding = .Integer8Bit := by
  simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
  rfl

private theorem decode_one_byte (input : Slice U8) (byte : U8) (tail : List U8) (order : Bool)
    (wire : input.val = byte :: tail) :
    DataFieldCoding.parse_with_order .Integer8Bit input order =
      ok (.Ok ⟨some (.Number (numberOf byte)), 1#usize⟩) := by
  obtain ⟨result, returned, checked⟩ := ProductionWholeFieldRecord.field_returns
    .Integer8Bit input order
  have token : ProductionNarrowInteger.integerValue [byte] order = .Number (numberOf byte) := by
    have magnitude := BinaryField.signedInteger_value [byte] (by simp)
    have signed : BinaryField.signedInteger [byte] = byte.bv.toInt := by
      rw [BinaryField.signedInteger_twosComplement [byte] (by simp) (by simp)]
      change (((0#64 <<< 8) ||| byte.bv.setWidth 64).setWidth 8).toInt = byte.bv.toInt
      simp only [BitVec.zero_shiftLeft, BitVec.zero_or, BitVec.setWidth_setWidth_of_le byte.bv (by decide : 8 ≤ 64), BitVec.setWidth_eq]
    have ordered : NarrowPackingProof.ordered [byte] order = [byte] := by
      cases order <;> rfl
    simp [ProductionNarrowInteger.integerValue, numberOf, ordered, ← magnitude, signed]
  simp only [ProductionFields.outcome, ProductionIntegerPublic.fixedWidth,
    ProductionIntegerPublic.agrees, wire] at checked
  change (if 1 + 0 ≤ (byte :: tail).length then _ else _) at checked
  simp only [Nat.add_zero, List.length_cons, Nat.le_add_left, ↓reduceIte,
    List.drop_zero] at checked
  cases result with
  | Err error => contradiction
  | Ok field =>
    cases field with
    | mk value size =>
      obtain ⟨used, exactValue⟩ := checked
      have width : size = 1#usize := UScalar.eq_of_val_eq used
      change value = some (ProductionNarrowInteger.integerValue (List.take 1 (byte :: tail)) order) at exactValue
      simp [token] at exactValue
      subst value
      subst size
      exact returned

private theorem primary_returns (code : U8) (eligible : Eligible code) :
    ∃ metadata, values (primaryVib code) = ok (.Ok metadata) := by
  have checked := ProductionPrimaryVif.without_extensions code eligible.2.1
  change values (primaryVib code) ⦃ result => _ ⦄ at checked
  cases outcome : values (primaryVib code) with
  | ret outcomeValue =>
    cases outcomeValue with
    | Err error => simp [outcome, spec_ok] at checked
    | Ok info => exact ⟨info, rfl⟩
  | div => simp [outcome] at checked
  | vis e k => simp [outcome] at checked

private theorem primary_size (code : U8) : (primaryRaw code).get_size = ok 2#usize := by
  simp [primaryRaw, byteDib, primaryVib, RawDataRecordHeader.get_size, DataInformationBlock.get_size,
    ValueInformationBlock.get_size, ValueInformationBlock.proof_extension_size,
    ValueInformationBlock.proof_plaintext_size, core.option.Option.as_ref]
  have add (a b expected : Usize) (sum : a.val + b.val = expected.val) :
      a + b = ok expected := by
    have checked := Usize.add_spec (x := a) (y := b) (by rw [sum]; scalar_tac)
    cases returned : a + b with
    | ret out =>
      rw [returned, spec_ok] at checked
      rw [UScalar.eq_of_val_eq (checked.trans sum)]
    | div => simp [returned] at checked
    | vis _ _ => simp [returned] at checked
  rw [add 1#usize 0#usize 1#usize rfl, bind_ok, add 1#usize 0#usize 1#usize rfl,
    bind_ok, add 1#usize 1#usize 2#usize rfl]

def Sample (input : Slice U8) (code byte : U8) (tail : List U8) : Prop :=
  input.val = 0x01#u8 :: code :: byte :: tail

private theorem sample_raw (input : Slice U8) (code byte : U8) (tail : List U8)
    (wire : Sample input code byte tail) (eligible : Eligible code)
    (first : ProductionVifWire.SliceFirst)
    (split : m_bus_application_layer.core.slice.Slice.split_first input =
      ok (some (0x01#u8, input.drop 1#usize))) :
    ProductionConsumption.rawHeader input = ok (.Ok (primaryRaw code)) := by
  change input.val = 0x01#u8 :: code :: byte :: tail at wire
  have room : 1 ≤ input.length := by simp [Slice.length, wire]
  have nontext : code.val % 128 ≠ 124 := by have supported := eligible.2.1.1; omega
  have parsed := ProductionVifWire.single_byte_block first (input.drop 1#usize) code (byte :: tail)
    (by simp [Slice.drop, wire]) eligible.1 nontext
  simp [ProductionConsumption.rawHeader, RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
    DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
    split, DataInformationField.Insts.CoreConvertFromU8.from,
    DataInformationField.has_extension, DataInformationField.is_special_function,
    DataInformationBlock.get_size, core.option.Option.as_ref, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, room, parsed,
    primaryRaw, byteDib, primaryVib, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem primary_number (input : Slice U8) (code byte : U8) (tail : List U8)
    (wire : Sample input code byte tail) (eligible : Eligible code)
    (first : ProductionVifWire.SliceFirst)
    (split : m_bus_application_layer.core.slice.Slice.split_first input =
      ok (some (0x01#u8, input.drop 1#usize))) :
    readFirst (.VariableDataStructureWithoutTplHeader none input) ⦃ result =>
      ∃ record after, result = some (some (.Ok record), after) ∧
        record.data.value = some (.Number (numberOf byte)) ∧
        record.raw_bytes.val = [0x01#u8, code, byte] ∧
        after.offset.val = 3 ∧ after.data.val.drop 3 = tail ⦄ := by
  obtain ⟨metadata, converted⟩ := primary_returns code eligible
  change input.val = 0x01#u8 :: code :: byte :: tail at wire
  have decoded := decode_one_byte (input.drop 2#usize) byte tail false (by simp [Slice.drop, wire])
  let state : DataRecords := ⟨0#usize, input, false⟩
  have inside : state.offset.val < state.data.val.length := by simp [state, wire]
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by
    simp [state, wire]
  have base : state.data.drop state.offset = input := by
    apply Slice.ext
    simp [state, Slice.drop]
  let field : Data := ⟨some (.Number (numberOf byte)), 1#usize⟩
  let processed : ProcessedDataRecordHeader := ⟨some (adjusted (primaryVib code) byteDif), some metadata⟩
  have fits : (2#usize : Usize).val + (1#usize : Usize).val ≤ (state.data.drop state.offset).val.length := by
    simp [base, wire]
  let recordBytes : Slice U8 :=
    Slice.from ((state.data.drop state.offset).val.take ((2#usize : Usize).val + (1#usize : Usize).val))
      (by scalar_tac)
  let record : DataRecord := ⟨⟨primaryRaw code, processed⟩, field, recordBytes⟩
  have returned := processed_value_record state inside ordinary (primaryRaw code) (primaryVib code) metadata byteDif
    2#usize 1#usize field field record
    (by rw [base]; exact sample_raw input code byte tail wire eligible first split) rfl converted
    (ProductionDifMetadata.without_extension 0x01#u8) (primary_size code)
    (by simpa [base, byte_coding code eligible, field, state] using decoded)
    (ProductionRecordRelabel.nontext _ _ _ (by simp [field])) rfl fits
    (RecordAssembly.assemble_correct _ _ _ _)
  apply spec_mono (read_first (.VariableDataStructureWithoutTplHeader none input) state rfl _ returned)
  intro result checked
  obtain ⟨⟨item, after⟩, rfl, itemEq, remaining, _, cursor, _, _⟩ := checked
  change item = some (.Ok record) at itemEq
  refine ⟨record, after, by rw [itemEq], rfl, ?_, ?_, ?_⟩
  · simp [record, recordBytes, base, wire]
  · simpa [state] using cursor
  · change after.data = state.data at remaining
    simp [remaining, state, wire]

theorem volume_number (input : Slice U8) (tail : List U8)
    (wire : Sample input 0x13#u8 0x2A#u8 tail) (first : ProductionVifWire.SliceFirst)
    (split : m_bus_application_layer.core.slice.Slice.split_first input =
      ok (some (0x01#u8, input.drop 1#usize))) :
    readFirst (.VariableDataStructureWithoutTplHeader none input) ⦃ result =>
      ∃ record after, result = some (some (.Ok record), after) ∧
        record.data.value = some (.Number 42.0) ∧
        record.raw_bytes.val = [0x01#u8, 0x13#u8, 0x2A#u8] ∧
        after.offset.val = 3 ∧ after.data.val.drop 3 = tail ⦄ := by
  have fortyTwo : numberOf 0x2A#u8 = 42.0 := rfl
  simpa only [fortyTwo] using primary_number input 0x13#u8 0x2A#u8 tail wire
    (by unfold Eligible ProductionPrimaryVif.admits; decide) first split

#print axioms primary_number
#print axioms volume_number

end ProductionConcreteRecord
