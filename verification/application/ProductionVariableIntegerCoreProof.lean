import ProductionRecordObservationProof
import TrustedSizeOnFields
import ProductionVariableIntegerBodyProof
import ProductionVariableIntegerOrderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible rawFor primary_field first_ordinary)
open ProductionBcdRecord (valueObservation valueAgreement value_field_result)
open ProductionIntegerPublic (binaryWidth)

namespace ProductionVariableIntegerRecord

structure Tag where
  byte : U8
  low : 224 ≤ byte.val
  high : byte.val ≤ 246

def Tag.width (tag : Tag) : Nat := binaryWidth tag.byte

theorem Tag.bounded (tag : Tag) : tag.width ≤ 64 := by
  unfold Tag.width binaryWidth
  have low := tag.low
  have high := tag.high
  split_ifs <;> omega

private theorem capacity : 67 < 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

def Tag.used (tag : Tag) : Usize :=
  Usize.ofNatCore (tag.width + 1) (by have bound := tag.bounded; have h := capacity; omega)

def Tag.total (tag : Tag) : Usize :=
  Usize.ofNatCore (tag.width + 3) (by have bound := tag.bounded; have h := capacity; omega)

def decodedValue (bytes : List U8) (order : Bool) : DataType :=
  if bytes.length ≤ 8 then .Number (ProductionSignedRecord.numberOf order bytes)
  else .LossyNumber (ProductionWideInteger.signedValue bytes order)

theorem decoded_value (bytes : List U8) (order : Bool) :
    ProductionNarrowInteger.integerValue bytes order = decodedValue bytes order := by
  by_cases narrow : bytes.length ≤ 8
  · simp [decodedValue, narrow, ProductionSignedRecord.narrow_value order bytes narrow]
  · have nonempty : bytes.length ≠ 0 := by omega
    simp [decodedValue, ProductionNarrowInteger.integerValue, nonempty, narrow]

def expected (tag : Tag) (payload : List U8) (order : Bool) :
    core.result.Result DataType DataRecordError :=
  if tag.width ≤ payload.length then .Ok (decodedValue (payload.take tag.width) order)
  else .Err .InsufficientData

private theorem declared_size (tag : Tag) :
    RecordFieldWidth.variableSize tag.byte.val = some tag.used.val := by
  have low := tag.low
  have high := tag.high
  change RecordFieldWidth.variableSize tag.byte.val = some (binaryWidth tag.byte + 1)
  unfold RecordFieldWidth.variableSize binaryWidth
  split_ifs <;> simp_all <;> omega

private theorem field_size (body : Slice U8) (tag : Tag)
    (first : body.val.head? = some tag.byte) :
    DataFieldCoding.data_size .VariableLength body = ok (some tag.used) := by
  have checked := TrustedProductionFieldSize.size_correct .VariableLength body
  have width : ProductionFieldSize.declaredSize .VariableLength body.val = some tag.used.val := by
    simp only [ProductionFieldSize.declaredSize, first, Option.bind_some, declared_size]
  cases returned : DataFieldCoding.data_size .VariableLength body with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret output =>
    rw [returned, spec_ok, width] at checked
    cases output with
    | none => contradiction
    | some span => rw [UScalar.eq_of_val_eq (Option.some.inj checked)]

theorem field_ordered (body : Slice U8) (tag : Tag) (payload : List U8) (order : Bool)
    (wire : body.val = tag.byte :: payload) :
    DataFieldCoding.parse_with_order .VariableLength body order ⦃
      valueAgreement tag.used (expected tag payload order) ⦄ := by
  have first : body.val.head? = some tag.byte := by simp [wire]
  apply spec_mono (ProductionIntegerPublic.variable_ordered body order tag.byte
    (fun width => ProductionIntegerPublic.agrees body.val width 1 order)
    (fun width => ProductionIntegerPublic.variable_body body width order) first tag.low tag.high)
  intro output checked
  have fits : tag.width + 1 ≤ body.val.length ↔ tag.width ≤ payload.length := by simp [wire]
  change ProductionIntegerPublic.agrees body.val tag.width 1 _ output at checked
  unfold ProductionIntegerPublic.agrees at checked
  by_cases enough : tag.width ≤ payload.length
  · rw [ite_eq_left (fits.mpr enough)] at checked
    cases output with
    | Err error => contradiction
    | Ok data =>
      obtain ⟨size, value⟩ := checked
      have exactSize : data.size = tag.used := UScalar.eq_of_val_eq size
      rw [wire, decoded_value] at value
      simpa only [expected, enough, ite_true, valueAgreement, List.drop_succ_cons, List.drop_zero] using
        And.intro value exactSize
  · have short : ¬ tag.width + 1 ≤ body.val.length := fun enough' => enough (fits.mp enough')
    rw [ite_eq_right short] at checked
    subst output
    simp [expected, enough, valueAgreement]

theorem next_binary_ordered (input : Slice U8) (tag : Tag) (order : Bool)
    (code : U8) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: tag.byte :: payload) (eligible : Eligible code) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        valueObservation input tag.total (expected tag payload order) item count ⦄ := by
  let body := input.drop 2#usize
  have payloadBytes : body.val = tag.byte :: payload := by simp [body, Slice.drop, wire]
  have first : body.val.head? = some tag.byte := by simp [payloadBytes]
  have checked := field_ordered body tag payload order payloadBytes
  change DataFieldCoding.parse_with_order .VariableLength body order ⦃ _ ⦄ at checked
  cases returned : DataFieldCoding.parse_with_order .VariableLength body order with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret data =>
    rw [returned, spec_ok] at checked
    obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x0D#u8 code
      .VariableLength (tag.byte :: payload) wire eligible (by decide) (by decide) rfl data returned
    have total : tag.total.val = 2 + tag.used.val := by change tag.width + 3 = 2 + (tag.width + 1); omega
    have successFits : ∀ v, expected tag payload order = .Ok v → tag.total.val ≤ input.val.length := by
      intro v success
      by_cases enough : tag.width ≤ payload.length
      · change tag.width + 3 ≤ input.val.length
        rw [wire]
        simp only [List.length_cons]
        omega
      · simp [expected, enough] at success
    have notText : ∀ v, expected tag payload order = .Ok v → ∀ text, v ≠ .Text text := by
      intro v success text
      unfold expected at success
      split at success
      · cases success
        unfold decodedValue
        split <;> simp
      · contradiction
    obtain ⟨item, count, complete, exactReading⟩ := value_field_result input order (rawFor 0x0D#u8 code)
      metadata .VariableLength tag.used tag.total total data
      (expected tag payload order) (field_size body tag first) successFits notText checked
    rw [complete] at parsed
    apply spec_mono (first_ordinary input order 0x0D#u8 code (tag.byte :: payload) wire (by decide) item count parsed)
    intro result stepped
    exact ⟨item, count, stepped, exactReading⟩

end ProductionVariableIntegerRecord
