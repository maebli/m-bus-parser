import ProductionRecordObservationProof
import ProductionVariableFieldSyntaxProof
import ProductionBcdVariableOrderProof
import TrustedSizeOnFields
import ProductionHeaderStdProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor primary_field first_ordinary)
open ProductionBcdRecord (valueObservation valueAgreement preserving_field_result)

namespace ProductionTextRecord

set_option maxHeartbeats 4000000 in
private theorem no_orthogonal_label (state : ValueLabels) (empty : state.rest.vife.val = [])
    (absent : ∀ label ∈ state.current.val, label ≠ .InverseCompactProfile) :
    proof_label_any state .InverseCompactProfile = ok false := by
  generalize size : state.current.val.length = n
  induction n using Nat.strong_induction_on generalizing state with
  | ind n ih =>
    rw [proof_label_any.eq_def]
    have nextLabel : ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next state = ok
        (match state.current.val with
        | [] => (none, state)
        | first :: _ => (some first, ⟨state.current.drop 1#usize, state.rest⟩)) := by
      cases labels : state.current.val with
      | nil =>
        rw [ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next]
        unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop
        rw [loop.eq_1]
        unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body
        dsimp only
        rw [ProductionHeaderStd.split_exact, labels]
        simp only [List.head?_nil, Option.map_none, bind_ok]
        unfold OrthogonalVifes.Insts.CoreIterTraitsIteratorIteratorVifInfo.next
        rw [proof_orthogonal_next.eq_def, ProductionHeaderStd.split_exact, empty]
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, TrustedProductionFieldSize.option_residual_correct]
      | cons label tail =>
        rw [ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next]
        unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop
        rw [loop.eq_1]
        unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body
        dsimp only
        rw [ProductionHeaderStd.split_exact, labels]
        simp
    rw [nextLabel]
    cases labels : state.current.val with
    | nil => simp
    | cons label tail =>
      have distinct := absent label (by simp [labels])
      have compare : ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq label .InverseCompactProfile = ok false := by
        cases label <;> simp_all [ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq, ValueLabel.read_discriminant]
      dsimp only
      simp only [bind_ok]
      change Aeneas.Std.bind (ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq label .InverseCompactProfile)
        (fun equal => if equal then ok true else proof_label_any
          ⟨state.current.drop 1#usize, state.rest⟩ .InverseCompactProfile) = _
      simp only [compare, bind_ok, Bool.false_eq_true, ite_false]
      have shorter : (state.current.drop 1#usize).val.length < n := by
        simp [labels] at size ⊢
        omega
      apply ih _ shorter ⟨state.current.drop 1#usize, state.rest⟩ empty
      · intro value member
        apply absent
        simp [labels] at member ⊢
        exact Or.inr member
      · rfl

private theorem primary_label_absent (code : Nat) :
    ∀ label ∈ (ProductionPrimaryVif.ordinary code).1, label ≠ .InverseCompactProfile := by
  by_cases first : code < 88
  · simp only [ProductionPrimaryVif.ordinary, first, ite_true]
    split <;> simp
    split <;> simp
  · by_cases second : code < 108
    · simp only [ProductionPrimaryVif.ordinary, first, second, ite_true, ite_false]
      split <;> simp
    · simp only [ProductionPrimaryVif.ordinary, first, second, ite_false]
      split <;> simp
      split <;> simp

theorem primary_not_inverse (code : U8) (admitted : ProductionPrimaryVif.admits code)
    (value : ValueInformation) (parsed : values (primaryVib code) = ok (.Ok value)) :
    value.has_label .InverseCompactProfile = ok false := by
  have checked := ProductionPrimaryVif.without_extensions code admitted
  change values (primaryVib code) ⦃ _ ⦄ at checked
  rw [parsed, spec_ok] at checked
  unfold ValueInformation.has_label ValueInformation.labels
  simp only [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone, bind_ok]
  apply no_orthogonal_label _ checked.2.2
  intro label member
  have labels := congrArg Prod.fst checked.1
  change value.head_labels.val = _ at labels
  change label ∈ value.head_labels.val at member
  rw [labels] at member
  exact primary_label_absent _ label member

private theorem usize_capacity : 258 < 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

def used (tag : U8) : Usize :=
  Usize.ofNatCore (tag.val + 1) (by
    have h := usize_capacity
    have b : tag.val < 256 := by scalar_tac
    omega)

def total (tag : U8) : Usize :=
  Usize.ofNatCore (tag.val + 3) (by
    have h := usize_capacity
    have b : tag.val < 256 := by scalar_tac
    omega)

def textBytes (order : Bool) (payload : List U8) (tag : U8) : List U8 :=
  if order then payload.take tag.val else (payload.take tag.val).reverse

def textValue (tag : U8) (payload : List U8) (order : Bool) : TextUnit :=
  ⟨Slice.from (payload.take tag.val) (by
    have b : tag.val ≤ Usize.max := by scalar_tac
    exact (List.length_take_le _ _).trans b), order⟩

def expected (tag : U8) (payload : List U8) (order : Bool) :
    core.result.Result DataType DataRecordError :=
  if tag.val ≤ payload.length then .Ok (.Text (textValue tag payload order))
  else .Err .InsufficientData

theorem field_text (body : Slice U8) (order : Bool) (tag : U8) (payload : List U8)
    (wire : body.val = tag :: payload) (bounded : tag.val ≤ 191) :
    DataFieldCoding.parse_with_order .VariableLength body order ⦃
      valueAgreement (used tag) (expected tag payload order) ⦄ := by
  have first : body.val.head? = some tag := by simp [wire]
  apply spec_mono (ProductionFieldExtras.text_correct body order tag first bounded)
  intro outcome checked
  unfold ProductionFieldExtras.textOutcome at checked
  rw [wire] at checked
  by_cases enough : tag.val ≤ payload.length
  · have fits : tag.val + 1 ≤ (tag :: payload).length := by simp [enough]
    rw [ite_eq_left fits] at checked
    obtain ⟨text, data, rfl, value, size, bytes, exactOrder⟩ := checked
    have same : text = textValue tag payload order := by
      rcases text with ⟨contents, bits⟩
      change bits = order at exactOrder
      subst bits
      have sameBytes : contents = (textValue tag payload order).bytes := by
        apply Slice.ext
        simpa [textValue] using bytes
      simp [sameBytes, textValue]
    have exactSize : data.size = used tag := UScalar.eq_of_val_eq size
    simp [expected, enough, valueAgreement, value, exactSize, same]
  · have short : ¬ tag.val + 1 ≤ (tag :: payload).length := by simp [enough]
    rw [ite_eq_right short] at checked
    subst outcome
    simp [expected, enough, valueAgreement]

private theorem field_width (body : Slice U8) (tag : U8) (payload : List U8)
    (wire : body.val = tag :: payload) (bounded : tag.val ≤ 191) :
    DataFieldCoding.data_size .VariableLength body = ok (some (used tag)) := by
  have checked := TrustedProductionFieldSize.size_correct .VariableLength body
  have known : ProductionFieldSize.declaredSize .VariableLength body.val = some (used tag).val := by
    simp only [ProductionFieldSize.declaredSize, wire, List.head?_cons, Option.bind_some]
    have low : tag.val < 192 := by omega
    simp [RecordFieldWidth.variableSize, low, used, Usize.ofNatCore_val_eq]
  cases returned : DataFieldCoding.data_size .VariableLength body with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret span =>
    rw [returned, spec_ok, known] at checked
    cases span with
    | none => contradiction
    | some span => rw [UScalar.eq_of_val_eq (Option.some.inj checked)]

theorem next_text_ordered (input : Slice U8) (order : Bool) (code tag : U8)
    (payload : List U8) (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        valueObservation input (total tag) (expected tag payload order) item count ⦄ := by
  let body := input.drop 2#usize
  have bytes : body.val = tag :: payload := by simp [body, Slice.drop, wire]
  have checked := field_text body order tag payload bytes bounded
  cases returned : DataFieldCoding.parse_with_order .VariableLength body order with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret data =>
    rw [returned, spec_ok] at checked
    obtain ⟨metadata, value, parsedValue, hasValue, parsed⟩ := primary_field input order 0x0D#u8 code
      .VariableLength (tag :: payload) wire eligible (by decide) (by decide) rfl data returned
    have notInverse := primary_not_inverse code eligible.2.1 value parsedValue
    have sized : (total tag).val = 2 + (used tag).val := by
      change tag.val + 3 = 2 + (tag.val + 1)
      omega
    have successFits : ∀ expectedValue, expected tag payload order = .Ok expectedValue →
        (total tag).val ≤ input.val.length := by
      intro value success
      unfold expected at success
      split at success
      · change tag.val + 3 ≤ input.val.length
        rw [wire]
        simp only [List.length_cons]
        omega
      · contradiction
    have preserves : ∀ datum, data = .Ok datum →
        DataRecord.proof_relabel_data datum metadata order = ok datum := by
      intro datum same
      rw [same] at checked
      cases datum with
      | mk value size =>
        by_cases enough : tag.val ≤ payload.length
        · simp only [expected, enough, ite_true, valueAgreement] at checked
          obtain ⟨reading, _⟩ := checked
          subst value
          simpa using ProductionRecordRelabel.text_with_metadata
            (textValue tag payload order) size metadata order _ hasValue false notInverse
        · simp [expected, enough, valueAgreement] at checked
    obtain ⟨item, count, exact, observed⟩ := preserving_field_result input order (rawFor 0x0D#u8 code)
      metadata .VariableLength (used tag) (total tag) sized data (expected tag payload order)
      (field_width body tag payload bytes bounded) successFits preserves checked
    rw [exact] at parsed
    apply spec_mono (first_ordinary input order 0x0D#u8 code (tag :: payload) wire (by decide) item count parsed)
    intro result stepped
    exact ⟨item, count, stepped, observed⟩

def characterBytes (text : TextUnit) : List U8 :=
  if text.msb_first then text.bytes.val else text.bytes.val.reverse

theorem next_text_bytes_ordered (input : Slice U8) (order : Bool) (code tag : U8)
    (payload : List U8) (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) (fits : tag.val ≤ payload.length) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record text, StepResult ⟨0#usize, input, order⟩ (.Ok record) (total tag) result ∧
        record.data.value = some (.Text text) ∧
        text.bytes.val = payload.take tag.val ∧ text.msb_first = order ∧
        characterBytes text = textBytes order payload tag ∧
        result.2.data.val.drop result.2.offset.val = payload.drop tag.val ⦄ := by
  apply spec_mono (next_text_ordered input order code tag payload wire eligible bounded)
  intro result outcome
  obtain ⟨item, count, step, observed⟩ := outcome
  have inside : (total tag).val ≤ input.val.length := by
    change tag.val + 3 ≤ input.val.length
    rw [wire]
    simp only [List.length_cons]
    omega
  have totalCount := UScalar.eq_of_val_eq (observed.1.trans (Nat.min_eq_left inside))
  subst count
  cases item with
  | Err error => simp [valueObservation, expected, fits] at observed
  | Ok record =>
    simp only [valueObservation, expected, fits, ite_true] at observed
    refine ⟨record, _, step, observed.2.1, by simp [textValue], rfl, ?_, ?_⟩
    · simp [characterBytes, textBytes, textValue]
    · rw [step.2.1, step.2.2.2.1, wire]
      change (0x0D#u8 :: code :: tag :: payload).drop (0 + (tag.val + 3)) = payload.drop tag.val
      rw [Nat.zero_add]
      have dropCount : tag.val + 3 = (tag.val + 1 + 1 + 1) := by omega
      rw [dropCount]
      simp

theorem missing_length_ordered (input : Slice U8) (order : Bool) (code : U8)
    (wire : input.val = [0x0D#u8, code]) (eligible : Eligible code) :
    next ⟨0#usize, input, order⟩ ⦃
      StepResult ⟨0#usize, input, order⟩ (.Err .InsufficientData) input.len ⦄ := by
  let body := input.drop 2#usize
  have empty : body.val = [] := by simp [body, Slice.drop, wire]
  have returned := ProductionBcd.missing_variable_ordered body order empty
  obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x0D#u8 code .VariableLength [] wire eligible
    (by decide) (by decide) rfl _ returned
  have declared : DataFieldCoding.data_size .VariableLength body = ok none := by
    have checked := TrustedProductionFieldSize.size_correct .VariableLength body
    cases returned : DataFieldCoding.data_size .VariableLength body with
    | div => simp [returned] at checked
    | vis _ _ => simp [returned] at checked
    | ret span =>
      simp [returned, spec_ok, ProductionFieldSize.declaredSize, empty] at checked
      cases span <;> simp_all
  change DataFieldCoding.data_size .VariableLength (input.drop 2#usize) = ok none at declared
  have dispatch : DataRecord.parse input order 0#usize = ok (.Err .InsufficientData, input.len) := by
    rw [parsed]
    simp [ProductionWholeFieldRecord.fieldResult, declared]
  exact first_ordinary input order 0x0D#u8 code [] wire (by decide) _ _ dispatch

end ProductionTextRecord
