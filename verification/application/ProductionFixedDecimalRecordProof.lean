import SignedSampleOnWired
import BcdFastOnWired

open m_bus_parser Aeneas Aeneas.Std Result WP
open m_bus_application_layer data_record data_information variable_user_data
open ProductionRecordIterator ProductionSignedRecord ProductionProcessedHeader

namespace ProductionFixedDecimalRecord

inductive Width
  | two | four | six | eight | twelve

def Width.dif : Width → U8
  | .two => 9#u8
  | .four => 10#u8
  | .six => 11#u8
  | .eight => 12#u8
  | .twelve => 14#u8

def Width.digits : Width → Usize
  | .two => 2#usize
  | .four => 4#usize
  | .six => 6#usize
  | .eight => 8#usize
  | .twelve => 12#usize

def Width.size : Width → Usize
  | .two => 1#usize
  | .four => 2#usize
  | .six => 3#usize
  | .eight => 4#usize
  | .twelve => 6#usize

def Width.info (width : Width) : DataInformation :=
  ProductionDifMetadata.metadata width.dif (ProductionDifMetadata.baseStorage width.dif)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension width.dif) 1#usize

def numberOf (total : U64) (negative : Bool) : Float :=
  if total.val = 0 then 0.0
  else total.val.toUInt64.toFloat * (if negative then (-1 : Int) else 1).toInt64.toFloat

theorem value_at_field (input : Slice U8) (width : Width) (field tail : List U8)
    (total : U64) (negative order : Bool) (wire : input.val = field ++ tail)
    (sized : field.length = width.size.val)
    (digits : ProductionBcd.magnitude (if order then field else field.reverse) = .Ok (total.val, negative)) :
    width.info.data_field_coding.parse_with_order input order = ok (.Ok ⟨some (.Number (numberOf total negative)), width.size⟩) := by
  have fixed : ProductionBcd.fixedDigits width.info.data_field_coding = some width.digits := by cases width <;> rfl
  have checked := ProductionBcd.fixed_ordered _ _ input order fixed
  have count : width.digits.val / 2 = width.size.val := by cases width <;> rfl
  have fits : width.size.val ≤ input.val.length := by simp [wire, ← sized]
  have segment : input.val.take width.size.val = field := by rw [wire, ← sized]; simp
  cases ran : width.info.data_field_coding.parse_with_order input order with
  | div => simp [ran] at checked
  | vis _ _ => simp [ran] at checked
  | ret result =>
    rw [ran, spec_ok] at checked
    simp only [ProductionBcd.fastAgrees, count, fits, ite_true, segment, digits] at checked
    cases result with
    | Err err => contradiction
    | Ok value =>
      obtain ⟨mag, sign, scale, magnitude, effective, used, returned⟩ := checked
      have magEq : mag = total := UScalar.eq_of_val_eq (Prod.mk.inj (core.result.Result.Ok.inj magnitude)).1
      have signEq := (Prod.mk.inj (core.result.Result.Ok.inj magnitude)).2
      subst mag
      subst sign
      cases value with
      | mk data size =>
        have sizeEq : size = width.size := UScalar.eq_of_val_eq used
        subst size
        simp only at returned
        subst data
        simp [numberOf, bcdSignedNumber, effective]

theorem invalid_field (input : Slice U8) (width : Width) (field tail : List U8) (order : Bool)
    (err : DataRecordError) (wire : input.val = field ++ tail) (sized : field.length = width.size.val)
    (invalid : ProductionBcd.magnitude (if order then field else field.reverse) = .Err err) :
    width.info.data_field_coding.parse_with_order input order = ok (.Err err) := by
  have fixed : ProductionBcd.fixedDigits width.info.data_field_coding = some width.digits := by cases width <;> rfl
  have checked := ProductionBcd.fixed_ordered _ _ input order fixed
  have count : width.digits.val / 2 = width.size.val := by cases width <;> rfl
  have fits : width.size.val ≤ input.val.length := by simp [wire, ← sized]
  have segment : input.val.take width.size.val = field := by rw [wire, ← sized]; simp
  cases ran : width.info.data_field_coding.parse_with_order input order with
  | div => simp [ran] at checked
  | vis _ _ => simp [ran] at checked
  | ret result =>
    rw [ran, spec_ok] at checked
    simp only [ProductionBcd.fastAgrees, count, fits, ite_true, segment, invalid] at checked
    cases result with
    | Err error => rw [core.result.Result.Err.inj checked]
    | Ok data =>
      obtain ⟨mag, sign, scale, impossible, _⟩ := checked
      contradiction

theorem at_offset (state : DataRecords) (width : Width) (code : U8) (field tail : List U8) (total : U64) (negative : Bool)
    (wire : state.data.val.drop state.offset.val = width.dif :: code :: (field ++ tail))
    (eligible : Eligible code) (sized : field.length = width.size.val)
    (digits : ProductionBcd.magnitude (if state.msb_first then field else field.reverse) = .Ok (total.val, negative)) :
    next state ⦃ result => ∃ record after, result = (some (.Ok record), after) ∧
      primaryHeaderAgrees width.dif code width.info record ∧ record.data.value = some (.Number (numberOf total negative)) ∧
      record.raw_bytes.val = width.dif :: code :: field ∧ after.offset.val = state.offset.val + 2 + field.length ∧
      after.data = state.data ∧ after.msb_first = state.msb_first ∧ after.data.val.drop after.offset.val = tail ⦄ := by
  apply numeric_at_offset state width.dif code field tail width.info width.size (numberOf total negative)
    wire eligible sized (by cases width <;> decide) (by cases width <;> decide) (ProductionDifMetadata.without_extension width.dif)
  have coding : (adjusted (primaryVib code) width.info).data_field_coding = width.info.data_field_coding := by
    simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
  rw [coding]
  exact value_at_field _ width field tail total negative _ (by simp [Slice.drop, wire]) sized digits

theorem invalid_at_offset (state : DataRecords) (width : Width) (code : U8) (field tail : List U8)
    (err : DataRecordError) (wire : state.data.val.drop state.offset.val = width.dif :: code :: (field ++ tail))
    (eligible : Eligible code) (sized : field.length = width.size.val)
    (invalid : ProductionBcd.magnitude (if state.msb_first then field else field.reverse) = .Err err) :
    next state ⦃ fun (item, after) => item = some (.Err err) ∧ after.data = state.data ∧
      after.msb_first = state.msb_first ∧ after.offset.val = state.offset.val + 2 + field.length ∧
      after.data.val.drop after.offset.val = tail ⦄ := by
  let input := state.data.drop state.offset
  let raw := rawFor width.dif code
  let vib := primaryVib code
  have bytes : input.val = width.dif :: code :: (field ++ tail) := by simpa [input, Slice.drop] using wire
  have rawParsed := raw_primary input width.dif code (field ++ tail) bytes eligible
    (by cases width <;> decide) (by cases width <;> decide)
  obtain ⟨value, valuesOk⟩ := primary_returns code eligible
  let metadata : ProcessedDataRecordHeader := ⟨some (adjusted vib width.info), some value⟩
  have met : process raw = ok (.Ok metadata) := by
    have decoded : ProductionDifMetadata.convert raw.data_information_block = ok (.Ok width.info) :=
      ProductionDifMetadata.without_extension width.dif
    rw [with_value raw vib rfl value valuesOk, decoded, bind_ok]
  have coding : (adjusted vib width.info).data_field_coding = width.info.data_field_coding := by
    simp [adjusted, vib, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
  have failed := invalid_field (input.drop 2#usize) width field tail state.msb_first err
    (by simp [Slice.drop, bytes]) sized invalid
  have declared : width.info.data_field_coding.data_size (input.drop 2#usize) = ok (some width.size) := by cases width <;> rfl
  let total : Usize := match width with
    | .two => 3#usize | .four => 4#usize | .six => 5#usize | .eight => 6#usize | .twelve => 8#usize
  have extent : total.val = 2 + field.length := by rw [sized]; cases width <;> rfl
  have scalarSum : total.val = width.size.val + (2#usize : Usize).val := by rw [extent, sized]; change 2 + _ = _ + 2; omega
  have bound : width.size.val + (2#usize : Usize).val ≤ Usize.max := by rw [← scalarSum]; scalar_tac
  have sum : Usize.checked_add width.size 2#usize = some total := by
    have checked := Usize.checked_add_bv_spec width.size 2#usize
    cases h : Usize.checked_add width.size 2#usize with
    | none => rw [h] at checked; exact False.elim (Nat.not_lt_of_ge bound checked)
    | some n => rw [h] at checked; exact congrArg some (UScalar.eq_of_val_eq (checked.2.1.trans scalarSum.symm))
  have fits : (2#usize).val ≤ input.val.length := by simp [bytes]
  have full : total ≤ input.len := by change total.val ≤ input.val.length; simp [extent, bytes]; omega
  have nonzero : total ≠ 0#usize := by
    intro zero
    have n := congrArg UScalar.val zero
    change total.val = 0 at n
    omega
  have parsed : DataRecord.parse input state.msb_first 0#usize = ok (.Err err, total) := by
    unfold process at met
    change ProductionConsumption.rawHeader input = ok (.Ok raw) at rawParsed
    unfold ProductionConsumption.rawHeader at rawParsed
    have size : raw.get_size = ok 2#usize := primary_size _ _
    simp only [DataRecord.parse, rawParsed, bind_ok, met, size, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits, ite_true, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, metadata, core.option.Option.as_ref, core.option.Option.map_or,
      DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding.call_once,
      coding, failed, declared, core.option.Option.and_then,
      DataRecord.parse.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once, sum, core.option.Option.filter,
      DataRecord.parse.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once, full]
    simp [nonzero]
  have inside : state.offset.val < state.data.val.length := by
    have len := congrArg List.length wire
    simp only [List.length_drop, List.length_cons] at len
    omega
  have head : state.data.val[state.offset.val] = width.dif := by
    rw [List.drop_eq_getElem_cons inside] at wire
    exact (List.cons.inj wire).1
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by rw [head]; cases width <;> decide
  apply spec_mono (error_recovery state inside ordinary err total parsed)
  rintro ⟨item, after⟩ ⟨bad, data, sameOrder, count, _, _⟩
  refine ⟨bad, data, sameOrder, by omega, ?_⟩
  rw [data, count, ← List.drop_drop, wire, extent]
  simp [Nat.add_comm 2]

theorem truncated_at_offset (state : DataRecords) (width : Width) (code : U8) (field : List U8)
    (wire : state.data.val.drop state.offset.val = width.dif :: code :: field) (eligible : Eligible code)
    (short : field.length < width.size.val) :
    next state ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = state.data ∧ after.msb_first = state.msb_first ⦄ := by
  let input := state.data.drop state.offset
  have inputBytes : input.val = width.dif :: code :: field := by simpa [input, Slice.drop] using wire
  let body := input.drop 2#usize
  have bodyBytes : body.val = field := by simp [body, inputBytes, Slice.drop]
  apply exhausted_primary_error state width.dif (code :: field) wire (by cases width <;> decide)
  apply truncated_primary_parse input state.msb_first width.dif code field width.info width.size inputBytes eligible
    (by cases width <;> decide) (by cases width <;> decide) (ProductionDifMetadata.without_extension width.dif) short
  · have fixed : ProductionBcd.fixedDigits width.info.data_field_coding = some width.digits := by cases width <;> rfl
    have span : width.digits.val / 2 = width.size.val := by cases width <;> rfl
    have checked := ProductionBcd.fixed_ordered _ _ body state.msb_first fixed
    have coding : (adjusted (primaryVib code) width.info).data_field_coding = width.info.data_field_coding := by
      simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
    rw [coding]
    change width.info.data_field_coding.parse_with_order body state.msb_first = _
    cases ran : width.info.data_field_coding.parse_with_order body state.msb_first with
    | div => simp [ran] at checked
    | vis _ _ => simp [ran] at checked
    | ret result =>
      rw [ran, spec_ok] at checked
      simpa [ProductionBcd.fastAgrees, span, bodyBytes, Nat.not_le_of_lt short] using checked
  · simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
    cases width <;> rfl

#print axioms at_offset
#print axioms invalid_at_offset
#print axioms truncated_at_offset

end ProductionFixedDecimalRecord
