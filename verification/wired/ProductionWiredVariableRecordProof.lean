import TextRecordOnWired
import VariableIntegerRecordOnWired
import VariableBcdRecordOnWired
import ProductionWiredClearRecordsProof
import WiredIteratorClosureProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_application_layer data_information data_record variable_user_data m_bus_core
open ProductionWiredRoot ProductionRecordIterator ProductionMetadataIterator
open ProductionSignedRecord (Eligible primary_field first_ordinary)
open ProductionBcdRecord (valueObservation numericObservation)

namespace ProductionWiredVariableRecord

def reservedError : DataRecordError :=
  .DataInformationError (.Unimplemented (toStr "Variable length parsing for reserved length values"))

def numeric (reading : core.result.Result Float DataRecordError) : core.result.Result DataType DataRecordError :=
  match reading with
  | .Ok value => .Ok (.Number value)
  | .Err error => .Err error

inductive Tagged (input : Slice U8) (order : Bool) (payload : List U8) :
    U8 → Usize → core.result.Result DataType DataRecordError → Prop
  | text (tag : U8) (bounded : tag.val ≤ 191) :
      Tagged input order payload tag (ProductionTextRecord.total tag) (ProductionTextRecord.expected tag payload order)
  | binary (tag : ProductionVariableIntegerRecord.Tag) :
      Tagged input order payload tag.byte tag.total (ProductionVariableIntegerRecord.expected tag payload order)
  | packed (width : ProductionVariableBcd.Width) (negative : Bool) :
      Tagged input order payload (width.tag negative) width.total
        (numeric (ProductionVariableBcd.expected (width.tag negative :: payload) width negative order))
  | reserved (tag : U8) (reserved : ProductionFieldExtras.reservedVariableLength tag) :
      Tagged input order payload tag input.len (.Err reservedError)

def FieldStep (input : Slice U8) (order : Bool) (total : Usize)
    (reading : core.result.Result DataType DataRecordError) : Prop :=
  next ⟨0#usize, input, order⟩ ⦃ result =>
    ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
      valueObservation input total reading item count ⦄

def BodyOutcome (input : Slice U8) (order : Bool) (bytes : List U8) : Prop :=
  match bytes with
  | [] => next ⟨0#usize, input, order⟩ ⦃ StepResult ⟨0#usize, input, order⟩ (.Err .InsufficientData) input.len ⦄
  | tag :: payload => ∃ total reading, Tagged input order payload tag total reading ∧ FieldStep input order total reading

private theorem packed_width (tag : U8) (negative : Bool)
    (range : if negative then 208 ≤ tag.val ∧ tag.val ≤ 217 else 192 ≤ tag.val ∧ tag.val ≤ 201) :
    ∃ width : ProductionVariableBcd.Width, width.tag negative = tag := by
  have limits : tag.val - (if negative then 208 else 192) < 10 := by
    cases negative <;> simp at range ⊢ <;> omega
  let index : Fin 10 := ⟨tag.val - (if negative then 208 else 192), limits⟩
  have selected : ∃ width : ProductionVariableBcd.Width, width.bytes = index.val := by
    generalize index = n
    fin_cases n
    · exact ⟨.digits0, rfl⟩
    · exact ⟨.digits2, rfl⟩
    · exact ⟨.digits4, rfl⟩
    · exact ⟨.digits6, rfl⟩
    · exact ⟨.digits8, rfl⟩
    · exact ⟨.digits10, rfl⟩
    · exact ⟨.digits12, rfl⟩
    · exact ⟨.digits14, rfl⟩
    · exact ⟨.digits16, rfl⟩
    · exact ⟨.digits18, rfl⟩
  obtain ⟨width, sized⟩ := selected
  refine ⟨width, UScalar.eq_of_val_eq ?_⟩
  change (if negative then 208 else 192) + width.bytes = tag.val
  rw [sized]
  cases negative <;> simp [index] at range ⊢ <;> omega

private theorem reserved_step (input : Slice U8) (order : Bool) (code tag : U8) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (reserved : ProductionFieldExtras.reservedVariableLength tag) :
    FieldStep input order input.len (.Err reservedError) := by
  let body := input.drop 2#usize
  have bytes : body.val = tag :: payload := by simp [body, Slice.drop, wire]
  have outcome := ProductionFieldExtras.variable_length_reserved body order tag payload bytes reserved
  obtain ⟨result, returned, rfl⟩ := ProductionIteratorClosure.result_exists outcome
  obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x0D#u8 code .VariableLength
    (tag :: payload) wire eligible (by decide) (by decide) rfl _ returned
  have declared : DataFieldCoding.data_size .VariableLength body = ok none := by
    obtain ⟨size, ran, check⟩ := ProductionIteratorClosure.result_exists
      (TrustedProductionFieldSize.size_correct .VariableLength body)
    have noneSize : ProductionFieldSize.declaredSize .VariableLength body.val = none := by
      unfold ProductionFieldSize.declaredSize
      simp only [bytes, List.head?_cons, Option.bind_some]
      unfold RecordFieldWidth.variableSize ProductionFieldExtras.reservedVariableLength at *
      split_ifs <;> first | rfl | omega
    rw [noneSize] at check
    cases size with
    | none => exact ran
    | some _ => contradiction
  have dispatch : DataRecord.parse input order 0#usize = ok (.Err reservedError, input.len) := by
    rw [parsed]
    change DataFieldCoding.data_size .VariableLength (input.drop 2#usize) = ok none at declared
    simp [ProductionWholeFieldRecord.fieldResult, declared, reservedError]
  apply spec_mono (first_ordinary input order 0x0D#u8 code (tag :: payload) wire (by decide) _ _ dispatch)
  intro result step
  exact ⟨_, _, step, by simp [valueObservation]⟩

private theorem packed_step (input : Slice U8) (order : Bool) (code : U8)
    (width : ProductionVariableBcd.Width) (negative : Bool) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: width.tag negative :: payload)
    (eligible : Eligible code) :
    FieldStep input order width.total (numeric (ProductionVariableBcd.expected
      (width.tag negative :: payload) width negative order)) := by
  apply spec_mono (ProductionVariableBcd.next_variable_bcd_ordered input width negative order code payload wire eligible)
  intro result checked
  obtain ⟨item, count, step, observed⟩ := checked
  refine ⟨item, count, step, ?_⟩
  cases read : ProductionVariableBcd.expected (width.tag negative :: payload) width negative order <;> rw [read] at observed <;>
    cases item <;> exact observed

theorem payload (input : Slice U8) (order : Bool) (code : U8) (bytes : List U8)
    (wire : input.val = 0x0D#u8 :: code :: bytes) (eligible : Eligible code) :
    BodyOutcome input order bytes := by
  cases bytes with
  | nil => exact ProductionTextRecord.missing_length_ordered input order code wire eligible
  | cons tag payload =>
    by_cases text : tag.val ≤ 191
    · exact ⟨_, _, .text tag text, ProductionTextRecord.next_text_ordered input order code tag payload wire eligible text⟩
    by_cases positive : 192 ≤ tag.val ∧ tag.val ≤ 201
    · obtain ⟨width, rfl⟩ := packed_width tag false positive
      exact ⟨_, _, .packed width false, packed_step input order code width false payload wire eligible⟩
    by_cases negative : 208 ≤ tag.val ∧ tag.val ≤ 217
    · obtain ⟨width, rfl⟩ := packed_width tag true negative
      exact ⟨_, _, .packed width true, packed_step input order code width true payload wire eligible⟩
    by_cases binary : 224 ≤ tag.val ∧ tag.val ≤ 246
    · let btag : ProductionVariableIntegerRecord.Tag := ⟨tag, binary.1, binary.2⟩
      exact ⟨_, _, .binary btag, ProductionVariableIntegerRecord.next_binary_ordered input btag order code payload wire eligible⟩
    have reserved : ProductionFieldExtras.reservedVariableLength tag := by
      unfold ProductionFieldExtras.reservedVariableLength
      omega
    exact ⟨_, _, .reserved tag reserved, reserved_step input order code tag payload wire eligible reserved⟩

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : Function) (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: 0x0D#u8 :: code :: bytes))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : Eligible code) :
    ∃ packet input, parse strict wire = ok (.Ok packet) ∧
      packet.data_records = some ⟨0#usize, input, false⟩ ∧ input.val = 0x0D#u8 :: code :: bytes ∧
      BodyOutcome input false bytes := by
  obtain ⟨frame, body, _, _, source, parsed⟩ :=
    ProductionWiredClearRecords.from_wire wire strict control ci function address _ link plain
  exact ⟨_, body.drop 1#usize, parsed, rfl, source, payload _ false code bytes source eligible⟩

#print axioms payload
#print axioms from_wire

end ProductionWiredVariableRecord
