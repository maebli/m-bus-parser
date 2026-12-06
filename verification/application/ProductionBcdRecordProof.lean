import ProductionSignedRecordProof
import ProductionRecordObservationProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor raw_primary primary_size primary_returns)

namespace ProductionBcdRecord

inductive Width
  | digits2 | digits4 | digits6 | digits8 | digits12

def Width.dif : Width → U8
  | .digits2 => 0x09#u8
  | .digits4 => 0x0A#u8
  | .digits6 => 0x0B#u8
  | .digits8 => 0x0C#u8
  | .digits12 => 0x0E#u8

def Width.size : Width → Usize
  | .digits2 => 1#usize
  | .digits4 => 2#usize
  | .digits6 => 3#usize
  | .digits8 => 4#usize
  | .digits12 => 6#usize

def Width.coding : Width → DataFieldCoding
  | .digits2 => .BCD2Digit
  | .digits4 => .BCD4Digit
  | .digits6 => .BCD6Digit
  | .digits8 => .BCD8Digit
  | .digits12 => .BCDDigit12

def Width.total : Width → Usize
  | .digits2 => 3#usize
  | .digits4 => 4#usize
  | .digits6 => 5#usize
  | .digits8 => 6#usize
  | .digits12 => 8#usize

def wireMagnitude (body : List U8) (width : Width) (order : Bool) :
    core.result.Result (Nat × Bool) DataRecordError :=
  if width.size.val ≤ body.length then
    let bytes := body.take width.size.val
    ProductionBcd.magnitude (if order then bytes else bytes.reverse)
  else .Err .InsufficientData

def expected (body : List U8) (width : Width) (order : Bool) :
    core.result.Result Float DataRecordError :=
  match wireMagnitude body width order with
  | .Ok (mag, negative) => .Ok (number mag negative)
  | .Err error => .Err error

theorem fixed_magnitude_bound (body : List U8) (width : Width) (order : Bool)
    (mag : Nat) (negative : Bool) (decoded : wireMagnitude body width order = .Ok (mag, negative)) :
    mag < 1000000000000 := by
  unfold wireMagnitude at decoded
  split at decoded
  · rename_i fits
    have bound := integer_bound _ _ _ decoded
    have length : (body.take width.size.val).length = width.size.val := by simp [fits]
    cases order <;> simp [length] at bound <;> cases width <;> exact bound.trans_le (by decide)
  · cases decoded

private theorem signed_output (mag : U64) (sign : I32) (negative : Bool)
    (exactSign : sign.val = if negative then -1 else 1) :
    bcdSignedNumber mag sign = number mag.val negative := by
  unfold bcdSignedNumber number
  rw [exactSign]

private theorem field_matches (body : Slice U8) (width : Width) (order : Bool)
    (field : core.result.Result Data DataRecordError)
    (decoded : ProductionFields.outcome width.coding body order field) :
    fieldAgreement width.size (expected body.val width order) field := by
  unfold fieldAgreement
  have widthLaw :
      ProductionFields.outcome width.coding body order =
        ProductionBcd.fastAgrees body.val order width.size.val 1 := by
    cases width <;> rfl
  rw [widthLaw] at decoded
  by_cases fits : width.size.val ≤ body.val.length
  · simp only [ProductionBcd.fastAgrees, fits, ite_true] at decoded
    unfold expected wireMagnitude
    rw [ite_eq_left fits]
    cases field with
    | Err error => rw [← decoded]
    | Ok datum =>
      obtain ⟨mag, negative, sign, agrees, effective, size, reading⟩ := decoded
      rw [← agrees]
      exact ⟨reading.trans (congrArg (fun float : Float => some (DataType.Number float)) (signed_output mag sign negative effective)),
        UScalar.eq_of_val_eq size⟩
  · simp [ProductionBcd.fastAgrees, fits] at decoded
    subst field
    simp [expected, wireMagnitude, fits]

def sample (input : Slice U8) (width : Width) (code : U8) (body : List U8) : Prop :=
  input.val = width.dif :: code :: body

def observation (input : Slice U8) (width : Width) (body : List U8) (order : Bool)
    (item : Item) (count : Usize) : Prop :=
  numericObservation input width.total (expected body width order) item count

private theorem total_val (width : Width) : width.total.val = 2 + width.size.val := by cases width <;> rfl

private theorem field_result (input : Slice U8) (width : Width) (body : List U8) (order : Bool)
    (raw : RawDataRecordHeader) (metadata : ProcessedDataRecordHeader)
    (wire : (input.drop 2#usize).val = body)
    (field : core.result.Result Data DataRecordError)
    (checked : ProductionFields.outcome width.coding (input.drop 2#usize) order field) :
    ∃ item count, ProductionWholeFieldRecord.fieldResult input order raw metadata width.coding
      2#usize field = ok (item, count) ∧ observation input width body order item count := by
  refine numeric_field_result input order raw metadata width.coding width.size width.total
    (total_val width) field (expected body width order) ?_ ?_ ?_
  · cases width <;> rfl
  · intro value modeled
    have fitsBody : width.size.val ≤ body.length := by
      by_contra absent
      simp [expected, wireMagnitude, absent] at modeled
    have length : body.length = input.val.length - 2 := by rw [← wire]; simp
    rw [total_val]
    have positive : 0 < width.size.val := by cases width <;> decide
    omega
  · simpa only [wire] using field_matches _ width order field checked

theorem next_fixed (input : Slice U8) (width : Width) (code : U8) (body : List U8) (order : Bool)
    (wire : sample input width code body) (eligible : Eligible code) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        observation input width body order item count ⦄ := by
  change input.val = width.dif :: code :: body at wire
  let state : DataRecords := ⟨0#usize, input, order⟩
  let raw := rawFor width.dif code
  let vib := primaryVib code
  let dif := ProductionDifMetadata.metadata width.dif (ProductionDifMetadata.baseStorage width.dif)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension width.dif) 1#usize
  have inside : state.offset.val < state.data.val.length := by simp [state, wire]
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by
    cases width <;> simp [state, wire, Width.dif]
  have base : state.data.drop state.offset = input := by
    apply Slice.ext
    simp [state, Slice.drop]
  have fits : 2 ≤ input.val.length := by simp [wire]
  have header : ProductionConsumption.rawHeader (state.data.drop state.offset) = ok (.Ok raw) := by
    rw [base]
    exact raw_primary input width.dif code body wire eligible (by cases width <;> decide) (by cases width <;> decide)
  obtain ⟨value, returned⟩ := primary_returns code eligible
  obtain ⟨field, decoded, forwarded⟩ :=
    ProductionWholeFieldRecord.iterator_with_field state inside ordinary raw vib value dif 2#usize header rfl
      returned (ProductionDifMetadata.without_extension width.dif) (primary_size width.dif code)
      (by simpa [base] using fits)
  have coding : (adjusted vib dif).data_field_coding = width.coding := by
    simp [adjusted, vib, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
    cases width <;> rfl
  rw [base, coding] at forwarded
  rw [base, coding] at decoded
  obtain ⟨item, count, complete, checked⟩ := field_result input width body order raw
    ⟨some (adjusted vib dif), some value⟩ (by simp [Slice.drop, wire]) field decoded
  exact spec_mono (forwarded item count complete) (fun _ steps => ⟨item, count, steps, checked⟩)

theorem complete_from_next (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (order : Bool) (post : Item → Usize → Prop)
    (selected : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (first : next ⟨0#usize, input, order⟩ ⦃ result => ∃ item count,
      StepResult ⟨0#usize, input, order⟩ item count result ∧ post item count ⦄) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      post item count ∧ final.data = input ∧ final.msb_first = order ∧
      final.offset.val = input.val.length := by
  let state : DataRecords := ⟨0#usize, input, order⟩
  obtain absent | ⟨begin, items, final, elected, run, same, finalOrder, done, _⟩ :=
    ProductionIteratorStd.complete_run ascii block
  · rw [selected] at absent
    cases Result.ok_injective absent
  · rw [selected] at elected
    have equal : state = begin := Option.some.inj (Result.ok_injective elected)
    subst begin
    change next state ⦃ _ ⦄ at first
    cases run with
    | stop returned =>
      rw [returned, spec_ok] at first
      obtain ⟨item, count, stopped, _⟩ := first
      have impossible : none = some item := stopped.1
      contradiction
    | yield returned rest =>
      rw [returned, spec_ok] at first
      obtain ⟨item, count, stepped, exactItem⟩ := first
      have equalItem := Option.some.inj stepped.1
      rw [equalItem] at returned
      exact ⟨item, count, _, final, .yield returned rest, exactItem, same, finalOrder, done⟩

theorem complete_fixed (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (width : Width) (code : U8) (body : List U8) (order : Bool)
    (selected : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : sample input width code body) (eligible : Eligible code) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      observation input width body order item count ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  complete_from_next ascii block input order _ selected (next_fixed input width code body order wire eligible)

theorem complete_clear_long_fixed (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (code : U8) (body : List U8)
    (clear : header.is_encrypted = ok false) (wire : sample input width code body) (eligible : Eligible code) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (item :: rest) final ∧
      observation input width body header.lsb_order item count ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_fixed ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input width code body header.lsb_order _ wire eligible
  rw [selects_records]
  simp [selection, clear]

theorem sign_and_order_example :
    wireMagnitude [0x12#u8, 0xF3#u8] .digits4 false = .Ok (312, true) ∧
    wireMagnitude [0x12#u8, 0xF3#u8] .digits4 true = .Err ProductionBcd.invalid := ⟨rfl, rfl⟩

#print axioms fixed_magnitude_bound
#print axioms next_fixed
#print axioms complete_fixed
#print axioms complete_clear_long_fixed

end ProductionBcdRecord
