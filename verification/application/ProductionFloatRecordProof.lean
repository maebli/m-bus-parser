import ProductionBcdRecordProof
import ProductionFloatWireProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor primary_field first_ordinary)
open ProductionBcdRecord (numericObservation numeric_field_result fieldAgreement)

namespace ProductionFloatRecord

def expected (wire : List U8) (order : Bool) : core.result.Result Float DataRecordError :=
  match wire with
  | a :: b :: c :: d :: _ => .Ok (widened order a b c d)
  | _ => .Err .InsufficientData

theorem field_exact (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .Real32Bit input header ⦃
      fieldAgreement 4#usize (expected input.val (ProductionBcd.headerOrder header)) ⦄ := by
  rw [ProductionBcd.public_order, ProductionFieldExtras.real32, spec_ok]
  let order := ProductionBcd.headerOrder header
  change fieldAgreement 4#usize (expected input.val order) (ProductionFieldExtras.realValue input.val order)
  rcases input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try exact rfl
  refine ⟨?_, rfl⟩
  exact congrArg (fun bits => some (DataType.Number (Float32.ofBits bits).toFloat))
    (bit_cast order a b c d)

theorem field_nan (input : Slice U8) (header : Option LongTplHeader) (a b c d : U8) (tail : List U8)
    (wire : input.val = a :: b :: c :: d :: tail)
    (encoded : nanEncoding (wireBits (ProductionBcd.headerOrder header) a b c d))
    (widen_nan : Float32.nan.toFloat.isNaN = true) :
    DataFieldCoding.parse .Real32Bit input header ⦃ result =>
      ∃ data, result = .Ok data ∧ data.size = 4#usize ∧
        ∃ value, data.value = some (.Number value) ∧ value.isNaN = true ⦄ := by
  apply spec_mono (field_exact input header)
  intro result checked
  rw [wire] at checked
  change fieldAgreement 4#usize (.Ok (widened (ProductionBcd.headerOrder header) a b c d)) result at checked
  cases result with
  | Err error => contradiction
  | Ok data =>
    obtain ⟨reading, count⟩ := checked
    exact ⟨data, rfl, count, _, reading, by rw [widened, nan_input _ encoded, widen_nan]⟩

theorem next_real32 (input : Slice U8) (header : Option LongTplHeader)
    (code : U8) (payload : List U8)
    (wire : input.val = 0x05#u8 :: code :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        numericObservation input 6#usize (expected payload order) item count ⦄ := by
  dsimp only
  let order := ProductionBcd.headerOrder header
  let body := input.drop 2#usize
  have payloadBytes : body.val = payload := by simp [body, Slice.drop, wire]
  have checked := field_exact body header
  rw [ProductionBcd.public_order, ProductionFieldExtras.real32, spec_ok, payloadBytes] at checked
  let field := ProductionFieldExtras.realValue payload order
  have returned : DataFieldCoding.parse_with_order .Real32Bit body order = ok field := by
    rw [ProductionFieldExtras.real32, payloadBytes]
  obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x05#u8 code .Real32Bit
    payload wire eligible (by decide) (by decide) rfl field returned
  have successFits : ∀ value, expected payload order = .Ok value → (6#usize).val ≤ input.val.length := by
    intro value success
    rcases payload with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals simp [expected, wire] at success ⊢
  obtain ⟨item, count, exactResult, observed⟩ :=
    numeric_field_result input order (rawFor 0x05#u8 code) metadata .Real32Bit 4#usize 6#usize
      rfl field (expected payload order) rfl successFits checked
  rw [exactResult] at parsed
  apply spec_mono (first_ordinary input order 0x05#u8 code payload wire (by decide) item count parsed)
  intro result stepped
  exact ⟨item, count, stepped, observed⟩

theorem next_real32_nan (input : Slice U8) (header : Option LongTplHeader) (code a b c d : U8)
    (tail : List U8) (wire : input.val = 0x05#u8 :: code :: a :: b :: c :: d :: tail)
    (eligible : Eligible code) (encoded : nanEncoding (wireBits (ProductionBcd.headerOrder header) a b c d))
    (widen_nan : Float32.nan.toFloat.isNaN = true) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record value, StepResult ⟨0#usize, input, order⟩ (.Ok record) 6#usize result ∧
        record.data.value = some (.Number value) ∧ value.isNaN = true ⦄ := by
  dsimp only
  have nextValue := next_real32 input header code (a :: b :: c :: d :: tail) wire eligible
  apply spec_mono nextValue
  intro result checked
  obtain ⟨item, count, step, observed⟩ := checked
  have fits : (6#usize).val ≤ input.val.length := by simp [wire]
  have consumed : count = 6#usize := UScalar.eq_of_val_eq (observed.1.trans (Nat.min_eq_left fits))
  subst count
  cases item with
  | Err error => exact False.elim observed.2
  | Ok record =>
    exact ⟨record, _, step, observed.2.1, by rw [widened, nan_input _ encoded, widen_nan]⟩

theorem complete_real32 (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (header : Option LongTplHeader)
    (code : U8) (payload : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, ProductionBcd.headerOrder header⟩))
    (wire : input.val = 0x05#u8 :: code :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder header
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      numericObservation input 6#usize (expected payload order) item count ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  ProductionBcdRecord.complete_from_next ascii block input _ _ selected
    (next_real32 input header code payload wire eligible)

theorem complete_clear_long_real32 (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (code : U8) (payload : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : input.val = 0x05#u8 :: code :: payload) (eligible : Eligible code) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (item :: rest) final ∧
      numericObservation input 6#usize (expected payload header.lsb_order) item count ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_real32 ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input (some header) code payload _ wire eligible
  rw [selects_records]
  simp [selection, clear, ProductionBcd.headerOrder]

def reservedError : DataRecordError :=
  .DataInformationError (.Unimplemented (toStr "Variable length parsing for reserved length values"))

theorem reserved_field (body : Slice U8) (header : Option LongTplHeader) (tag : U8)
    (payload : List U8) (wire : body.val = tag :: payload) (reserved : 247 ≤ tag.val) :
    DataFieldCoding.parse .VariableLength body header = ok (.Err reservedError) := by
  rw [ProductionBcd.public_order]
  let order := ProductionBcd.headerOrder header
  have checked := ProductionFieldExtras.variable_length_reserved body order tag payload wire (.inr (.inr reserved))
  cases returned : DataFieldCoding.parse_with_order .VariableLength body order with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret data =>
    rw [returned, spec_ok] at checked
    rw [checked]
    rfl

private theorem reserved_size (body : Slice U8) (tag : U8) (payload : List U8)
    (wire : body.val = tag :: payload) (reserved : 247 ≤ tag.val) :
    DataFieldCoding.data_size .VariableLength body = ok none := by
  have width : ProductionFieldSize.declaredSize .VariableLength body.val = none := by
    simp only [ProductionFieldSize.declaredSize, wire, List.head?_cons, Option.bind_some]
    have bounded : tag.val < 256 := by scalar_tac
    unfold RecordFieldWidth.variableSize
    split_ifs <;> first | rfl | omega
  have checked := TrustedProductionFieldSize.size_correct .VariableLength body
  cases returned : DataFieldCoding.data_size .VariableLength body with
  | div => simp [returned] at checked
  | vis _ _ => simp [returned] at checked
  | ret result =>
    rw [returned, spec_ok, width] at checked
    cases result with
    | none => rfl
    | some size => contradiction

theorem next_reserved (input : Slice U8) (header : Option LongTplHeader) (code tag : U8)
    (payload : List U8) (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (reserved : 247 ≤ tag.val) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃
      StepResult ⟨0#usize, input, order⟩ (.Err reservedError) input.len ⦄ := by
  dsimp only
  let order := ProductionBcd.headerOrder header
  let body := input.drop 2#usize
  have bytes : body.val = tag :: payload := by simp [body, Slice.drop, wire]
  have returned := reserved_field body header tag payload bytes reserved
  rw [ProductionBcd.public_order] at returned
  obtain ⟨metadata, _, _, _, parsed⟩ := primary_field input order 0x0D#u8 code .VariableLength
    (tag :: payload) wire eligible (by decide) (by decide) rfl _ returned
  have declared : DataFieldCoding.data_size .VariableLength (input.drop 2#usize) = ok none :=
    reserved_size body tag payload bytes reserved
  have dispatch : DataRecord.parse input order 0#usize = ok (.Err reservedError, input.len) := by
    rw [parsed]
    simp [ProductionWholeFieldRecord.fieldResult, declared]
  exact first_ordinary input order 0x0D#u8 code (tag :: payload) wire (by decide) _ _ dispatch

theorem complete_reserved (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (header : Option LongTplHeader)
    (code tag : U8) (payload : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, ProductionBcd.headerOrder header⟩))
    (wire : input.val = 0x0D#u8 :: code :: tag :: payload) (eligible : Eligible code)
    (reserved : 247 ≤ tag.val) :
    let order := ProductionBcd.headerOrder header
    ∃ final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ [.Err reservedError] final ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length := by
  dsimp only
  let order := ProductionBcd.headerOrder header
  let state : DataRecords := ⟨0#usize, input, order⟩
  have first := next_reserved input header code tag payload wire eligible reserved
  obtain ⟨item, count, rest, final, run, firstItem, sameData, sameOrder, done⟩ :=
    ProductionBcdRecord.complete_from_next ascii block input order
      (fun item count => item = .Err reservedError ∧ count = input.len) selected
      (spec_mono first (fun _ stepped => ⟨.Err reservedError, input.len, stepped, rfl, rfl⟩))
  obtain ⟨rfl, rfl⟩ := firstItem
  cases run with
  | yield returned remaining =>
    change next state ⦃ _ ⦄ at first
    rw [returned, spec_ok] at first
    rename_i after
    have atEnd : after.offset.val = after.data.val.length := by
      rw [first.2.2.2.1, first.2.1]
      simp
    have noMore := skip_to_end after (le_of_eq atEnd) (by simp [atEnd])
    cases remaining with
    | stop stopped => exact ⟨final, .yield returned (.stop stopped), sameData, sameOrder, done⟩
    | yield extra remaining =>
      rw [noMore] at extra
      cases Result.ok_injective extra

#print axioms field_exact
#print axioms field_nan
#print axioms next_real32
#print axioms next_real32_nan
#print axioms complete_real32
#print axioms complete_clear_long_real32
#print axioms reserved_field
#print axioms next_reserved
#print axioms complete_reserved

end ProductionFloatRecord
