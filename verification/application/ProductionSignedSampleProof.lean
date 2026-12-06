import ProductionFixedIntegerProof
import ProductionProcessedRecordProof
import ProductionHeaderStdProof
import AssemblyOnRecordMetadata
import RecordRelabelProof
import PrimaryOnNumeric
import VifOnNumeric

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader

namespace ProductionSignedRecord

inductive Width
  | bits8 | bits16 | bits24 | bits32 | bits48 | bits64

def Width.dif : Width → U8
  | .bits8 => 0x01#u8
  | .bits16 => 0x02#u8
  | .bits24 => 0x03#u8
  | .bits32 => 0x04#u8
  | .bits48 => 0x06#u8
  | .bits64 => 0x07#u8

def Width.size : Width → Usize
  | .bits8 => 1#usize
  | .bits16 => 2#usize
  | .bits24 => 3#usize
  | .bits32 => 4#usize
  | .bits48 => 6#usize
  | .bits64 => 8#usize

def Width.coding : Width → DataFieldCoding
  | .bits8 => .Integer8Bit
  | .bits16 => .Integer16Bit
  | .bits24 => .Integer24Bit
  | .bits32 => .Integer32Bit
  | .bits48 => .Integer48Bit
  | .bits64 => .Integer64Bit

def primaryVib (code : U8) : ValueInformationBlock := ⟨⟨code⟩, none, none⟩

def rawFor (dif code : U8) : RawDataRecordHeader :=
  ⟨⟨⟨dif⟩, none⟩, some (primaryVib code)⟩

def primaryRaw (width : Width) (code : U8) : RawDataRecordHeader := rawFor width.dif code

def integerDif (width : Width) : DataInformation :=
  ProductionDifMetadata.metadata width.dif (ProductionDifMetadata.baseStorage width.dif)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension width.dif) 1#usize

def Eligible (code : U8) : Prop :=
  code.val < 128 ∧ ProductionPrimaryVif.admits code ∧
    code.val % 128 ≠ 0x6C ∧ code.val % 128 ≠ 0x6D

def signedValue (order : Bool) (field : List U8) : Int :=
  BinaryField.mathematicalValue (if order then field.reverse else field)

def numberOf (order : Bool) (field : List U8) : Float :=
  (signedValue order field).toInt64.toFloat

def signedLimit (field : List U8) : Int := (2 ^ (8 * field.length - 1) : Nat)

theorem signed_range (order : Bool) (field : List U8) (nonempty : 0 < field.length)
    (bounded : field.length ≤ 8) :
    -(signedLimit field) ≤ signedValue order field ∧ signedValue order field < signedLimit field := by
  let little := if order then field.reverse else field
  have span : little.length = field.length := by cases order <;> simp [little]
  have fits : little.length ≤ 8 := by omega
  obtain ⟨_, lower⟩ := BinaryField.littleEndian_magnitude little fits
  have radix : 2 ^ (8 * little.length) = 2 * (2 ^ (8 * field.length - 1)) := by
    rw [show 8 * little.length = 8 * field.length - 1 + 1 by omega, Nat.pow_succ']
  change -(signedLimit field) ≤ BinaryField.mathematicalValue little ∧
    BinaryField.mathematicalValue little < signedLimit field
  unfold signedLimit
  unfold BinaryField.mathematicalValue
  rw [radix] at lower ⊢
  split <;> omega

theorem narrow_value (order : Bool) (field : List U8) (bounded : field.length ≤ 8) :
    ProductionNarrowInteger.integerValue field order = .Number (numberOf order field) := by
  cases field with
  | nil => cases order <;> rfl
  | cons byte rest =>
    have small : rest.length < 8 := by simp only [List.length_cons] at bounded; omega
    simp [ProductionNarrowInteger.integerValue, NarrowPackingProof.ordered, numberOf, signedValue, small]

private theorem integer_coding (width : Width) (code : U8) (eligible : Eligible code) :
    (adjusted (primaryVib code) (integerDif width)).data_field_coding = width.coding := by
  simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
  cases width <;> rfl

theorem decode_integer (input : Slice U8) (width : Width) (field tail : List U8) (order : Bool)
    (wire : input.val = field ++ tail) (sized : field.length = width.size.val) :
    DataFieldCoding.parse_with_order width.coding input order =
      ok (.Ok ⟨some (.Number (numberOf order field)), width.size⟩) := by
  have fixed : ProductionIntegerPublic.fixedWidth width.coding = some width.size := by cases width <;> rfl
  have proof := ProductionIntegerPublic.fixed_ordered width.coding input width.size order fixed
  obtain ⟨result, returned, checked⟩ : ∃ result, DataFieldCoding.parse_with_order width.coding input order = ok result ∧
      ProductionIntegerPublic.agrees input.val width.size.val 0 order result := by
    cases got : DataFieldCoding.parse_with_order width.coding input order with
    | ret outcome => exact ⟨outcome, rfl, (spec_ok _).mp (got ▸ proof)⟩
    | div => simp [got] at proof
    | vis e k => simp [got] at proof
  have enough : width.size.val ≤ (field ++ tail).length := by simp [← sized]
  have bytes : (field ++ tail).take width.size.val = field := by rw [← sized]; simp
  have bounded : field.length ≤ 8 := by rw [sized]; cases width <;> decide
  simp only [ProductionIntegerPublic.agrees, wire,
    Nat.add_zero, enough, ite_true, List.drop_zero, bytes] at checked
  cases result with
  | Err error => contradiction
  | Ok data =>
    cases data with
    | mk value size =>
      obtain ⟨used, exactValue⟩ := checked
      have span : size = width.size := UScalar.eq_of_val_eq used
      change value = some (ProductionNarrowInteger.integerValue field order) at exactValue
      rw [narrow_value order field bounded] at exactValue
      subst value
      subst size
      exact returned

theorem primary_returns (code : U8) (eligible : Eligible code) :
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

theorem primary_size (dif code : U8) : (rawFor dif code).get_size = ok 2#usize := by
  simp [rawFor, primaryVib, RawDataRecordHeader.get_size, DataInformationBlock.get_size,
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

def Sample (input : Slice U8) (width : Width) (code : U8) (field tail : List U8) : Prop :=
  input.val = width.dif :: code :: (field ++ tail)

theorem raw_primary (input : Slice U8) (dif code : U8) (payload : List U8)
    (wire : input.val = dif :: code :: payload) (eligible : Eligible code)
    (noExtension : dif.val < 128) (ordinary : dif.val % 16 ≠ 15) :
    ProductionConsumption.rawHeader input = ok (.Ok (rawFor dif code)) := by
  have nontext : code.val % 128 ≠ 124 := by have supported := eligible.2.1.1; omega
  have parsed := ProductionVifWire.single_byte_block (fun _ => rfl)
    (input.drop 1#usize) code payload (by simp [Slice.drop, wire]) eligible.1 nontext
  have noExtensionFlag : DataInformationField.has_extension ⟨dif⟩ = ok false := by
    rw [ProductionDib.flag_correct]
    simp [ProductionDib.continued, Nat.not_le_of_lt noExtension]
  have ordinaryFlag : DataInformationField.is_special_function ⟨dif⟩ = ok false := by
    have mask : dif &&& 15#u8 ≠ 15#u8 := by
      intro same
      apply ordinary
      have numbers := congrArg UScalar.val same
      change dif.val &&& 15 = 15 at numbers
      exact (Nat.and_two_pow_sub_one_eq_mod dif.val 4).symm.trans numbers
    simp [DataInformationField.is_special_function, lift, mask]
  have readDif : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from input =
      ok (.Ok ⟨⟨dif⟩, none⟩) := by
    unfold DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
    rw [ProductionHeaderStd.split_exact input]
    simp [wire, DataInformationField.Insts.CoreConvertFromU8.from, noExtensionFlag]
  simp [ProductionConsumption.rawHeader, RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
    readDif, wire, ordinaryFlag, DataInformationBlock.get_size, core.option.Option.as_ref,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, parsed,
    rawFor, primaryVib, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

def primaryHeaderAgrees (dif code : U8) (info : DataInformation) (record : DataRecord) : Prop :=
  let header := record.data_record_header
  header.raw_data_record_header = rawFor dif code ∧
    header.processed_data_record_header.data_information = some (adjusted (primaryVib code) info) ∧
    ∃ value, header.processed_data_record_header.value_information = some value ∧
      ProductionPrimaryVif.publicAgrees (code.val % 128) value

def headerAgrees (width : Width) (code : U8) (record : DataRecord) : Prop :=
  primaryHeaderAgrees width.dif code (integerDif width) record

theorem numeric_at_offset (state : DataRecords) (dif code : U8) (field tail : List U8)
    (info : DataInformation) (size : Usize) (number : Float)
    (wire : state.data.val.drop state.offset.val = dif :: code :: (field ++ tail))
    (eligible : Eligible code) (sized : field.length = size.val) (single : dif.val < 128) (normal : dif.val % 16 ≠ 15)
    (difInfo : ProductionDifMetadata.convert (rawFor dif code).data_information_block = ok (.Ok info))
    (decoded : (adjusted (primaryVib code) info).data_field_coding.parse_with_order
      ((state.data.drop state.offset).drop 2#usize) state.msb_first = ok (.Ok ⟨some (.Number number), size⟩)) :
    next state ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ primaryHeaderAgrees dif code info record ∧
        record.data.value = some (.Number number) ∧ record.raw_bytes.val = dif :: code :: field ∧
        after.offset.val = state.offset.val + 2 + field.length ∧ after.data = state.data ∧
        after.msb_first = state.msb_first ∧ after.data.val.drop after.offset.val = tail ⦄ := by
  let input := state.data.drop state.offset
  have inputWire : input.val = dif :: code :: (field ++ tail) := by
    simpa [input, Slice.drop, Slice.from_val] using wire
  obtain ⟨metadata, converted⟩ := primary_returns code eligible
  have exactValue := ProductionPrimaryVif.without_extensions code eligible.2.1
  change values (primaryVib code) ⦃ _ ⦄ at exactValue
  rw [converted, spec_ok] at exactValue
  have inside : state.offset.val < state.data.val.length := by
    have size := congrArg List.length wire
    simp only [List.length_drop, List.length_cons] at size
    omega
  have head : state.data.val[state.offset.val] = dif := by
    rw [List.drop_eq_getElem_cons inside] at wire
    exact (List.cons.inj wire).1
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by simpa [head] using normal
  let value : Data := ⟨some (.Number number), size⟩
  let processed : ProcessedDataRecordHeader := ⟨some (adjusted (primaryVib code) info), some metadata⟩
  have fits : (2#usize : Usize).val + size.val ≤ (state.data.drop state.offset).val.length := by
    change (2#usize : Usize).val + size.val ≤ input.val.length
    simp [inputWire, ← sized]
    omega
  let recordBytes : Slice U8 :=
    Slice.from ((state.data.drop state.offset).val.take ((2#usize : Usize).val + size.val))
      (by scalar_tac)
  let record : DataRecord := ⟨⟨rawFor dif code, processed⟩, value, recordBytes⟩
  have returned := processed_value_record state inside ordinary (rawFor dif code) (primaryVib code) metadata info
    2#usize size value value record
    (raw_primary input dif code (field ++ tail) inputWire eligible single normal) rfl converted
    difInfo (primary_size dif code)
    decoded
    (ProductionRecordRelabel.nontext _ _ _ (by simp [value])) rfl fits
    (RecordAssembly.assemble_correct _ _ _ _)
  apply spec_mono returned
  rintro ⟨item, after⟩ ⟨itemEq, remaining, orderEq, cursor, _, _⟩
  change item = some (.Ok record) at itemEq
  have header : primaryHeaderAgrees dif code info record := ⟨rfl, rfl, metadata, rfl, exactValue⟩
  refine ⟨record, after, by rw [itemEq], header, rfl, ?_, ?_, remaining, orderEq, ?_⟩
  · have suffixBytes : (state.data.drop state.offset).val = dif :: code :: (field ++ tail) := inputWire
    simp [record, recordBytes, suffixBytes, ← sized]
  · simpa [sized] using cursor
  · rw [remaining, cursor]
    change state.data.val.drop (state.offset.val + 2 + size.val) = tail
    rw [Nat.add_assoc, ← List.drop_drop, wire, ← sized]
    simp

theorem integer_at_offset (state : DataRecords) (width : Width) (code : U8) (field tail : List U8)
    (wire : state.data.val.drop state.offset.val = width.dif :: code :: (field ++ tail))
    (eligible : Eligible code) (sized : field.length = width.size.val) :
    next state ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ headerAgrees width code record ∧
        record.data.value = some (.Number (numberOf state.msb_first field)) ∧
        record.raw_bytes.val = width.dif :: code :: field ∧
        after.offset.val = state.offset.val + 2 + field.length ∧ after.data = state.data ∧
        after.msb_first = state.msb_first ∧ after.data.val.drop after.offset.val = tail ⦄ := by
  apply numeric_at_offset state width.dif code field tail (integerDif width) width.size (numberOf state.msb_first field)
    wire eligible sized (by cases width <;> decide) (by cases width <;> decide) (ProductionDifMetadata.without_extension width.dif)
  rw [integer_coding width code eligible]
  apply decode_integer _ width field tail _ _ sized
  simp [Slice.drop, wire]

theorem next_integer_with_header (input : Slice U8) (order : Bool) (width : Width) (code : U8) (field tail : List U8)
    (wire : Sample input width code field tail) (eligible : Eligible code)
    (sized : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ headerAgrees width code record ∧
        record.data.value = some (.Number (numberOf order field)) ∧
        record.raw_bytes.val = width.dif :: code :: field ∧
        after.offset.val = 2 + field.length ∧ after.data = input ∧ after.msb_first = order ∧
        after.data.val.drop (2 + field.length) = tail ⦄ := by
  let state : DataRecords := ⟨0#usize, input, order⟩
  have start : state.data.val.drop state.offset.val = width.dif :: code :: (field ++ tail) := by
    simpa [state, Sample] using wire
  apply spec_mono (integer_at_offset state width code field tail start eligible sized)
  rintro result ⟨record, after, ran, header, number, raw, cursor, data, byteOrder, suffix⟩
  have exactCursor : after.offset.val = 2 + field.length := by simpa [state] using cursor
  exact ⟨record, after, ran, header, number, raw, exactCursor, data, byteOrder, by simpa [exactCursor] using suffix⟩

theorem next_integer (input : Slice U8) (order : Bool) (width : Width) (code : U8) (field tail : List U8)
    (wire : Sample input width code field tail) (eligible : Eligible code)
    (sized : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧
        record.data.value = some (.Number (numberOf order field)) ∧
        record.raw_bytes.val = width.dif :: code :: field ∧
        after.offset.val = 2 + field.length ∧ after.data = input ∧ after.msb_first = order ∧
        after.data.val.drop (2 + field.length) = tail ⦄ := by
  apply spec_mono (next_integer_with_header input order width code field tail wire eligible sized)
  rintro outcome ⟨record, after, ran, _, observation⟩
  exact ⟨record, after, ran, observation⟩

theorem truncated_primary_parse (input : Slice U8) (order : Bool) (dif code : U8) (bytes : List U8)
    (info : DataInformation) (width : Usize) (wire : input.val = dif :: code :: bytes) (eligible : Eligible code)
    (single : dif.val < 128) (normal : dif.val % 16 ≠ 15)
    (difInfo : ProductionDifMetadata.convert (rawFor dif code).data_information_block = ok (.Ok info))
    (short : bytes.length < width.val)
    (failed : (adjusted (primaryVib code) info).data_field_coding.parse_with_order (input.drop 2#usize) order =
      ok (.Err .InsufficientData))
    (declared : (adjusted (primaryVib code) info).data_field_coding.data_size (input.drop 2#usize) = ok (some width)) :
    DataRecord.parse input order 0#usize = ok (.Err .InsufficientData, input.len) := by
  let raw := rawFor dif code
  let vib := primaryVib code
  have rawParsed := raw_primary input dif code bytes wire eligible
    single normal
  obtain ⟨value, valuesOk⟩ := primary_returns code eligible
  let metadata : ProcessedDataRecordHeader := ⟨some (adjusted vib info), some value⟩
  have met : process raw = ok (.Ok metadata) := by
    have decoded : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok info) :=
      difInfo
    rw [with_value raw vib rfl value valuesOk, decoded, bind_ok]
  have fits : (2#usize).val ≤ input.val.length := by simp [wire]
  have noRecovery : ∀ total : Usize, Usize.checked_add width 2#usize = some total → ¬ total ≤ input.len := by
    intro total found
    have sum := Usize.checked_add_bv_spec width 2#usize
    rw [found] at sum
    obtain ⟨_, result, _⟩ := sum
    change ¬total.val ≤ input.val.length
    rw [result, wire]
    simp only [List.length_cons]
    have two : (2#usize).val = 2 := rfl
    omega
  unfold process at met
  change ProductionConsumption.rawHeader input = ok (.Ok raw) at rawParsed
  unfold ProductionConsumption.rawHeader at rawParsed
  have size : raw.get_size = ok 2#usize := primary_size _ _
  simp only [DataRecord.parse, rawParsed, bind_ok, met, size, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits, ite_true, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, metadata, vib, core.option.Option.as_ref, core.option.Option.map_or,
    DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding.call_once,
    failed, declared, core.option.Option.and_then,
    DataRecord.parse.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once]
  cases count : Usize.checked_add width 2#usize with
  | none => simp [core.option.Option.filter]
  | some total =>
    simp [core.option.Option.filter,
      DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once, noRecovery total count]

private theorem truncated_parse (input : Slice U8) (order : Bool) (width : Width) (code : U8) (bytes : List U8)
    (wire : input.val = width.dif :: code :: bytes) (eligible : Eligible code)
    (short : bytes.length < width.size.val) :
    DataRecord.parse input order 0#usize = ok (.Err .InsufficientData, input.len) := by
  let body := input.drop 2#usize
  have bodyBytes : body.val = bytes := by simp [body, Slice.drop, wire]
  have checked := ProductionIntegerPublic.fixed_ordered width.coding body width.size order (by cases width <;> rfl)
  have failed : width.coding.parse_with_order body order = ok (.Err .InsufficientData) := by
    cases ran : width.coding.parse_with_order body order with
    | div => simp [ran] at checked
    | vis _ _ => simp [ran] at checked
    | ret outcome =>
      rw [ran, spec_ok] at checked
      simpa [ProductionIntegerPublic.agrees, bodyBytes, Nat.not_le_of_lt short] using checked
  have declared : width.coding.data_size body = ok (some width.size) := by cases width <;> rfl
  apply truncated_primary_parse input order width.dif code bytes (integerDif width) width.size wire eligible
    (by cases width <;> decide) (by cases width <;> decide) (ProductionDifMetadata.without_extension width.dif) short
  · simpa [integer_coding width code eligible] using failed
  · simpa [integer_coding width code eligible] using declared

theorem exhausted_primary_error (state : DataRecords) (dif : U8) (tail : List U8)
    (wire : state.data.val.drop state.offset.val = dif :: tail) (normal : dif.val % 16 ≠ 15)
    (parsed : DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize =
      ok (.Err .InsufficientData, (state.data.drop state.offset).len)) :
    next state ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = state.data ∧ after.msb_first = state.msb_first ⦄ := by
  let input := state.data.drop state.offset
  have inside : state.offset.val < state.data.val.length := by
    have size := congrArg List.length wire
    simp only [List.length_drop, List.length_cons] at size
    omega
  have head : state.data.val[state.offset.val] = dif := by
    rw [List.drop_eq_getElem_cons inside] at wire
    exact (List.cons.inj wire).1
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by simpa [head] using normal
  apply spec_mono (error_recovery state inside ordinary .InsufficientData input.len parsed)
  rintro ⟨item, after⟩ ⟨rfl, data, order, count, _, _⟩
  refine ⟨rfl, UScalar.eq_of_val_eq ?_, data, order⟩
  rw [data, count]
  simp [input, Slice.drop, Nat.add_sub_of_le (Nat.le_of_lt inside)]

theorem truncated_at_offset (state : DataRecords) (width : Width) (code : U8) (bytes : List U8)
    (wire : state.data.val.drop state.offset.val = width.dif :: code :: bytes)
    (eligible : Eligible code) (short : bytes.length < width.size.val) :
    next state ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = state.data ∧ after.msb_first = state.msb_first ⦄ := by
  apply exhausted_primary_error state width.dif (code :: bytes) wire (by cases width <;> decide)
  exact truncated_parse _ state.msb_first width code bytes (by simpa [Slice.drop] using wire) eligible short

theorem truncated_next (input : Slice U8) (order : Bool) (width : Width) (code : U8) (bytes : List U8)
    (wire : input.val = width.dif :: code :: bytes) (eligible : Eligible code)
    (short : bytes.length < width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ fun (item, after) =>
      item = some (.Err .InsufficientData) ∧ after.offset.val = input.val.length ∧
      after.data = input ∧ after.msb_first = order ⦄ := by
  apply spec_mono (truncated_at_offset ⟨0#usize, input, order⟩ width code bytes (by simpa using wire) eligible short)
  rintro ⟨item, after⟩ ⟨bad, stopped, data, preserved⟩
  exact ⟨bad, by simp [stopped, data], data, preserved⟩

structure SignedReading where
  width : Width
  code : U8
  field : List U8
  eligible : Eligible code
  sized : field.length = width.size.val

def SignedReading.bytes (reading : SignedReading) : List U8 :=
  reading.width.dif :: reading.code :: reading.field

def wireBytes (readings : List SignedReading) : List U8 :=
  readings.flatMap SignedReading.bytes

inductive Reads : DataRecords → List SignedReading → DataRecords → Prop where
  | done (cursor) : Reads cursor [] cursor
  | step {cursor after finalState : DataRecords} {reading : SignedReading} {rest : List SignedReading} {record : DataRecord}
      (returned : next cursor = ok (some (.Ok record), after))
      (header : headerAgrees reading.width reading.code record)
      (number : record.data.value = some (.Number (numberOf cursor.msb_first reading.field)))
      (raw : record.raw_bytes.val = reading.bytes)
      (count : after.offset.val = cursor.offset.val + reading.bytes.length)
      (data : after.data = cursor.data) (order : after.msb_first = cursor.msb_first)
      (remaining : Reads after rest finalState) : Reads cursor (reading :: rest) finalState

theorem integer_stream (readings : List SignedReading) (tail : List U8) (state : DataRecords)
    (source : state.data.val.drop state.offset.val = wireBytes readings ++ tail) :
    ∃ finalState, Reads state readings finalState ∧ finalState.data = state.data ∧
      finalState.msb_first = state.msb_first ∧ finalState.offset.val = state.offset.val + (wireBytes readings).length ∧
      finalState.data.val.drop finalState.offset.val = tail := by
  induction readings generalizing state with
  | nil => exact ⟨state, .done state, rfl, rfl, by simp [wireBytes], by simpa [wireBytes] using source⟩
  | cons reading rest ih =>
    have wire : state.data.val.drop state.offset.val =
        reading.width.dif :: reading.code :: (reading.field ++ (wireBytes rest ++ tail)) := by
      simpa [wireBytes, SignedReading.bytes, List.append_assoc] using source
    have checked := integer_at_offset state reading.width reading.code reading.field (wireBytes rest ++ tail)
      wire reading.eligible reading.sized
    cases ran : next state with
    | div => simp [ran] at checked
    | vis _ _ => simp [ran] at checked
    | ret result =>
      rw [ran, spec_ok] at checked
      obtain ⟨record, after, rfl, header, number, raw, count, data, order, suffix⟩ := checked
      obtain ⟨finalState, steps, sameData, sameOrder, finalCount, finalSuffix⟩ := ih after suffix
      have advanced : after.offset.val = state.offset.val + reading.bytes.length := by
        simp only [SignedReading.bytes, List.length_cons]
        omega
      refine ⟨finalState, .step ran header number raw advanced data order steps, sameData.trans data,
        sameOrder.trans order, ?_, finalSuffix⟩
      simp only [wireBytes, List.flatMap_cons, List.length_append]
      change finalState.offset.val = state.offset.val + (reading.bytes.length + (wireBytes rest).length)
      omega

theorem integer_stream_from_start (readings : List SignedReading) (tail : List U8) (bytes : Slice U8)
    (order : Bool) (source : bytes.val = wireBytes readings ++ tail) :
    ∃ after, Reads ⟨0#usize, bytes, order⟩ readings after ∧ after.data = bytes ∧
      after.msb_first = order ∧ after.offset.val = (wireBytes readings).length ∧
      after.data.val.drop after.offset.val = tail ∧
      (tail = [] → next after = ok (none, after)) := by
  obtain ⟨after, steps, data, sameOrder, cursor, suffix⟩ :=
    integer_stream readings tail ⟨0#usize, bytes, order⟩ (by simpa using source)
  have advance : after.offset.val = (wireBytes readings).length := by simpa using cursor
  refine ⟨after, steps, data, sameOrder, advance, suffix, ?_⟩
  rintro rfl
  have atEnd : after.offset = after.data.len := by
    apply UScalar.eq_of_val_eq
    change after.offset.val = after.data.val.length
    simp [advance, data, source]
  have bounded : after.offset.val ≤ after.data.val.length := by simp [atEnd]
  have ended := skip_to_end after bounded (by simp [suffix])
  simpa [← atEnd] using ended

#print axioms integer_stream

#print axioms truncated_next
#print axioms next_integer

end ProductionSignedRecord
