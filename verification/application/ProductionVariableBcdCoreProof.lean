import ProductionRecordObservationProof
import ProductionBcdVariableOrderProof
import TrustedSizeOnFields

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible rawFor primary_field first_ordinary)
open ProductionBcdRecord (numericObservation numeric_field_result fieldAgreement)

namespace ProductionVariableBcd

inductive Width
  | digits0 | digits2 | digits4 | digits6 | digits8 | digits10 | digits12 | digits14 | digits16 | digits18

def Width.bytes : Width → Nat
  | .digits0 => 0
  | .digits2 => 1
  | .digits4 => 2
  | .digits6 => 3
  | .digits8 => 4
  | .digits10 => 5
  | .digits12 => 6
  | .digits14 => 7
  | .digits16 => 8
  | .digits18 => 9

private theorem Width.bounded (width : Width) : width.bytes ≤ 9 := by
  cases width <;> decide

private theorem usizeCapacity : 12 < 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

def Width.size (width : Width) : Usize :=
  Usize.ofNatCore (width.bytes + 1) (by
    have small := width.bounded
    have capacity := usizeCapacity
    omega)

def Width.total (width : Width) : Usize :=
  Usize.ofNatCore (width.bytes + 3) (by
    have small := width.bounded
    have capacity := usizeCapacity
    omega)

def Width.tag (width : Width) (negative : Bool) : U8 :=
  U8.ofNatCore ((if negative then 208 else 192) + width.bytes) (by
    have small := width.bounded
    cases negative <;> change _ < 256 <;> simp <;> omega)

def initialSign (negative : Bool) : I32 :=
  if negative then (-1)#i32 else 1#i32

def signedAccumulation (value : Float) (sign : Int) : Float :=
  if value == 0.0 then 0.0 else value * sign.toInt64.toFloat

def expected (input : List U8) (width : Width) (negative order : Bool) :
    core.result.Result Float DataRecordError :=
  let bytes := width.bytes
  let digits := 2 * bytes
  let sign := (initialSign negative).val
  if bytes + 1 ≤ input.length then
    let payload := input.tail.take bytes
    if bytes ≤ 7 then
      match ProductionBcd.magnitude (if order then payload else payload.reverse) with
      | .Err error => .Err error
      | .Ok (value, marked) => .Ok (ProductionBcdRecord.number value (negative != marked))
    else
      match ProductionBcd.floatingScan payload digits order digits 0 0.0 1.0 with
      | .Err error => .Err error
      | .Ok (value, marked) => .Ok (signedAccumulation value (if marked then -sign else sign))
  else .Err .InsufficientData

theorem integer_magnitude_bound (input : List U8) (width : Width) (order : Bool)
    (fast : width.bytes ≤ 7) (magnitude : Nat) (marked : Bool)
    (decoded : let payload := input.tail.take width.bytes
      ProductionBcd.magnitude (if order then payload else payload.reverse) = .Ok (magnitude, marked)) :
    magnitude < 100000000000000 := by
  have bound := ProductionBcdRecord.integer_bound _ _ _ decoded
  have size : (input.tail.take width.bytes).length ≤ 7 :=
    (List.length_take_le _ _).trans fast
  have powerBound : 100 ^ (input.tail.take width.bytes).length ≤ 100 ^ 7 :=
    Nat.pow_le_pow_right (by decide) size
  cases order <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_reverse] at bound <;> exact bound.trans_le powerBound

def agrees (input : List U8) (width : Width) (negative order : Bool) :
    core.result.Result Data DataRecordError → Prop
  | .Err error => expected input width negative order = .Err error
  | .Ok datum => ∃ value, expected input width negative order = .Ok value ∧
      datum.value = some (.Number value) ∧ datum.size.val = width.bytes + 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem variable_bcd_ordered (input : Slice U8) (width : Width) (negative : Bool)
    (order : Bool) (first : input.val.head? = some (width.tag negative)) :
    DataFieldCoding.parse_with_order .VariableLength input order ⦃
      agrees input.val width negative order ⦄ := by
  have valid : (192 ≤ (width.tag negative).val ∧ (width.tag negative).val ≤ 201) ∨
      (208 ≤ (width.tag negative).val ∧ (width.tag negative).val ≤ 217) := by
    cases width <;> cases negative <;> decide
  apply spec_mono (ProductionBcd.variable_ordered input order (width.tag negative) first valid)
  intro out checked
  have route :
      (if (width.tag negative).val ≤ 201 then ProductionBcd.variableAgrees input.val
        ((width.tag negative).val - 192) 1#i32 order out
      else ProductionBcd.variableAgrees input.val ((width.tag negative).val - 208) (-1)#i32 order out) =
      ProductionBcd.variableAgrees input.val width.bytes (initialSign negative) order out := by
    cases width <;> cases negative <;> rfl
  rw [route] at checked
  by_cases fits : width.bytes + 1 ≤ input.val.length
  · simp only [ProductionBcd.variableAgrees, fits, ite_true] at checked
    obtain ⟨body, result, forwarded⟩ := checked
    have bodyWidth : (input.val.tail.take width.bytes).length = width.bytes := by simp; omega
    by_cases fast : width.bytes ≤ 7
    · have bodySpec : ProductionBcd.fastAgrees (input.val.tail.take width.bytes)
          order width.bytes (initialSign negative).val body := by
        simpa only [ProductionBcd.bodyAgrees, fast, ite_true] using result
      simp only [ProductionBcd.fastAgrees, bodyWidth, Nat.le_refl, ite_true, List.take_take, Nat.min_self] at bodySpec
      cases body with
      | Err error =>
        cases out with
        | Err actual =>
          change error = actual at forwarded
          subst actual
          change .Err error = ProductionBcd.magnitude _ at bodySpec
          change expected input.val width negative order = .Err error
          simp only [expected, fits, fast, ite_true, ← bodySpec]
        | Ok datum => contradiction
      | Ok decoded =>
        cases out with
        | Err error => contradiction
        | Ok datum =>
          obtain ⟨magnitude, marked, sign, decodedValue, signed, _, reading⟩ := bodySpec
          obtain ⟨forwardedValue, widthExact⟩ := forwarded
          have exactSign : sign.val = if negative != marked then -1 else 1 := by
            cases negative <;> cases marked <;> exact signed
          have signDefinition :
              bcdSignedNumber magnitude sign = ProductionBcdRecord.number magnitude.val (negative != marked) := by
            unfold bcdSignedNumber ProductionBcdRecord.number
            rw [exactSign]
          refine ⟨_, ?_, forwardedValue.trans (reading.trans (congrArg (fun value : Float => some (DataType.Number value)) signDefinition)), widthExact⟩
          simp only [expected, fits, fast, ite_true, ← decodedValue]
    · have slow := fast
      have bodySpec : ProductionBcd.floatingAgrees (input.val.tail.take width.bytes)
          (2 * width.bytes) order (initialSign negative).val body := by
        simpa only [ProductionBcd.bodyAgrees, slow, ite_false] using result
      have widthCount : (2 * width.bytes + 1) / 2 = width.bytes := by omega
      simp only [ProductionBcd.floatingAgrees, widthCount, bodyWidth, Nat.le_refl, ite_true] at bodySpec
      cases scan : ProductionBcd.floatingScan (input.val.tail.take width.bytes)
          (2 * width.bytes) order (2 * width.bytes) 0 0.0 1.0 with
      | Err error =>
        rw [scan] at bodySpec
        subst body
        cases out with
        | Err actual => simp [agrees, expected, fits, slow, scan, forwarded]
        | Ok datum => contradiction
      | Ok pair =>
        obtain ⟨value, marked⟩ := pair
        rw [scan] at bodySpec
        obtain ⟨sign, datum, returned, effective, _, decoded⟩ := bodySpec
        subst body
        cases out with
        | Err error => contradiction
        | Ok record =>
          obtain ⟨reading, widthExact⟩ := forwarded
          have signDefinition :
              bcdFloatSign value sign =
                signedAccumulation value (if marked then -(initialSign negative).val else (initialSign negative).val) := by
            simp [bcdFloatSign, signedAccumulation, effective]
          refine ⟨_, ?_, reading.trans (decoded.trans (congrArg (fun num : Float => some (DataType.Number num)) signDefinition)),
            widthExact⟩
          simp [expected, fits, slow, scan]
  · simp [ProductionBcd.variableAgrees, fits] at checked
    subst out
    simp [agrees, expected, fits]

private theorem field_size (body : Slice U8) (width : Width) (negative : Bool)
    (first : body.val.head? = some (width.tag negative)) :
    DataFieldCoding.data_size .VariableLength body = ok (some width.size) := by
  have checked := TrustedProductionFieldSize.size_correct .VariableLength body
  have exactSize : ProductionFieldSize.declaredSize .VariableLength body.val = some width.size.val := by
    simp only [ProductionFieldSize.declaredSize, first]
    cases width <;> cases negative <;> rfl
  cases returned : DataFieldCoding.data_size .VariableLength body with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret size =>
    rw [returned, spec_ok, exactSize] at checked
    cases size with
    | none => contradiction
    | some size =>
      have same : size = width.size := UScalar.eq_of_val_eq (Option.some.inj checked)
      rw [same]

set_option maxRecDepth 20000 in
theorem next_variable_bcd_ordered (input : Slice U8) (width : Width) (negative : Bool)
    (order : Bool) (code : U8) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: width.tag negative :: payload) (eligible : Eligible code) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        numericObservation input width.total (expected (width.tag negative :: payload) width negative order) item count ⦄ := by
  let body := input.drop 2#usize
  have payloadBytes : body.val = width.tag negative :: payload := by simp [body, Slice.drop, wire]
  have first : body.val.head? = some (width.tag negative) := by rw [payloadBytes]; rfl
  have checked := variable_bcd_ordered body width negative order first
  cases returned : DataFieldCoding.parse_with_order .VariableLength body order with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret data =>
    rw [returned, spec_ok] at checked
    let predicted := expected (width.tag negative :: payload) width negative order
    have eligibleResult : fieldAgreement width.size predicted data := by
      unfold fieldAgreement
      rw [payloadBytes] at checked
      cases data with
      | Err error =>
        change predicted = .Err error at checked
        simp [checked]
      | Ok datum =>
        obtain ⟨value, expectedValue, valueExact, length⟩ := checked
        change predicted = .Ok value at expectedValue
        rw [expectedValue]
        exact ⟨valueExact, UScalar.eq_of_val_eq (by cases width <;> exact length)⟩
    obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x0D#u8 code
      .VariableLength (width.tag negative :: payload) wire eligible (by decide) (by decide) rfl data returned
    have total : width.total.val = 2 + width.size.val := by cases width <;> rfl
    obtain ⟨item, count, complete, exactReading⟩ := numeric_field_result input order (rawFor 0x0D#u8 code)
      metadata .VariableLength width.size width.total total data predicted
      (field_size body width negative first) (by
        intro reading expectedReading
        by_contra overflow
        have truncated : ¬ width.bytes ≤ payload.length := by
          cases width <;> simp [wire, Width.total, Width.bytes] at overflow ⊢ <;> omega
        simp [predicted, expected, truncated] at expectedReading) eligibleResult
    rw [complete] at parsed
    apply spec_mono (first_ordinary input order 0x0D#u8 code (width.tag negative :: payload) wire (by decide) item count parsed)
    intro result stepped
    exact ⟨item, count, stepped, exactReading⟩

end ProductionVariableBcd
