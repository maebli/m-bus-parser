import ProductionWiredClearRecordsProof
import ProductionWiredReal32ExtentProof
import SignedSampleOnWired

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer data_information data_record variable_user_data m_bus_core
open ProductionWiredRoot ProductionRecordIterator ProductionSignedRecord ProductionProcessedHeader
open ProductionFloatRecord

namespace ProductionWiredReal32Record

def info : DataInformation :=
  ProductionDifMetadata.metadata 0x05#u8 (ProductionDifMetadata.baseStorage 0x05#u8)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension 0x05#u8) 1#usize

private theorem coding (code : U8) (eligible : Eligible code) :
    (adjusted (primaryVib code) info).data_field_coding = .Real32Bit := by
  simp [adjusted, primaryVib, ProductVifProof.calendarCoding, eligible.2.2.1, eligible.2.2.2]
  rfl

def ReadingAgrees (state : DataRecords) (code a b c d : U8) (tail : List U8)
    (result : Option Item × DataRecords) : Prop :=
  ∃ record after, result = (some (.Ok record), after) ∧
    primaryHeaderAgrees 0x05#u8 code info record ∧
    record.data.value = some (.Number (widened state.msb_first a b c d)) ∧
    record.raw_bytes.val = [0x05#u8, code, a, b, c, d] ∧
    after.offset.val = state.offset.val + 6 ∧ after.data = state.data ∧
    after.msb_first = state.msb_first ∧ after.data.val.drop after.offset.val = tail

theorem at_offset (state : DataRecords) (code a b c d : U8) (tail : List U8)
    (wire : state.data.val.drop state.offset.val = 0x05#u8 :: code :: a :: b :: c :: d :: tail)
    (eligible : Eligible code) : next state ⦃ ReadingAgrees state code a b c d tail ⦄ := by
  apply spec_mono (numeric_at_offset state 0x05#u8 code [a, b, c, d] tail info 4#usize
    (widened state.msb_first a b c d) wire eligible rfl (by decide) (by decide)
    (ProductionDifMetadata.without_extension 0x05#u8) ?_)
  · intro result reading
    simpa [ReadingAgrees, Nat.add_assoc] using reading
  · rw [coding code eligible, ProductionWiredReal32Extent.exact_field]
    simp [ProductionWiredReal32Extent.observed, Slice.drop, wire]

theorem nan_at_offset (state : DataRecords) (code a b c d : U8) (tail : List U8)
    (wire : state.data.val.drop state.offset.val = 0x05#u8 :: code :: a :: b :: c :: d :: tail)
    (eligible : Eligible code) (encoded : nanEncoding (wireBits state.msb_first a b c d)) :
    next state ⦃ result => ReadingAgrees state code a b c d tail result ∧
      ∃ record after, result = (some (.Ok record), after) ∧
        record.data.value = some (.Number Float32.nan.toFloat) ⦄ := by
  apply spec_mono (at_offset state code a b c d tail wire eligible)
  intro result reading
  refine ⟨reading, ?_⟩
  obtain ⟨record, after, selected, _, value, _⟩ := reading
  exact ⟨record, after, selected, by rw [value, widened, nan_input _ encoded]⟩

theorem truncated_at_offset (state : DataRecords) (code : U8) (bytes : List U8)
    (wire : state.data.val.drop state.offset.val = 0x05#u8 :: code :: bytes)
    (eligible : Eligible code) (short : bytes.length < 4) :
    next state ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = state.data ∧ after.msb_first = state.msb_first ⦄ := by
  apply exhausted_primary_error state 0x05#u8 (code :: bytes) wire (by decide)
  let input := state.data.drop state.offset
  have exactBytes : input.val = 0x05#u8 :: code :: bytes := by simpa [input, Slice.drop] using wire
  apply truncated_primary_parse input state.msb_first 0x05#u8 code bytes info 4#usize exactBytes eligible
    (by decide) (by decide) (ProductionDifMetadata.without_extension 0x05#u8) short
  · rw [coding code eligible, ProductionWiredReal32Extent.exact_field]
    simp only [Slice.drop, Slice.from_val, exactBytes]
    rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals simp [ProductionWiredReal32Extent.observed] at short ⊢
    omega
  · rw [coding code eligible]
    rfl

def PayloadOutcome (state : DataRecords) (code : U8) (bytes : List U8) : Prop :=
  match bytes with
  | a :: b :: c :: d :: tail => next state ⦃ ReadingAgrees state code a b c d tail ⦄
  | _ => next state ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
      after.offset = after.data.len ∧ after.data = state.data ∧ after.msb_first = state.msb_first ⦄

theorem payload (state : DataRecords) (code : U8) (bytes : List U8)
    (wire : state.data.val.drop state.offset.val = 0x05#u8 :: code :: bytes)
    (eligible : Eligible code) : PayloadOutcome state code bytes := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals first
  | exact at_offset state code a b c d tail wire eligible
  | exact truncated_at_offset state code _ wire eligible (by simp)

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci code a b c d : U8)
    (function : Function) (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val =
      .payload control function address (ci :: 0x05#u8 :: code :: a :: b :: c :: d :: tail))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : Eligible code) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧ next records ⦃ ReadingAgrees records code a b c d tail ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ :=
    ProductionWiredClearRecords.from_wire wire strict control ci function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  exact ⟨_, records, parsed, rfl, rfl, rfl, at_offset records code a b c d tail (by simpa [records] using source) eligible⟩

theorem truncated_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : Function) (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: 0x05#u8 :: code :: bytes))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (eligible : Eligible code) (short : bytes.length < 4) :
    ∃ packet records, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      next records ⦃ fun (item, after) => item = some (.Err .InsufficientData) ∧
        after.offset = after.data.len ∧ after.data = records.data ∧ after.msb_first = false ⦄ := by
  obtain ⟨frame, body, _, _, source, parsed⟩ :=
    ProductionWiredClearRecords.from_wire wire strict control ci function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  exact ⟨_, records, parsed, rfl, truncated_at_offset records code bytes (by simpa [records] using source) eligible short⟩

#print axioms at_offset
#print axioms nan_at_offset
#print axioms from_wire
#print axioms truncated_from_wire

end ProductionWiredReal32Record
