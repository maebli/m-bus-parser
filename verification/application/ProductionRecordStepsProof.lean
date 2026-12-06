import ProductionConsumptionProof
import ProductionRecordCursorProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.variable_user_data

noncomputable section
namespace ProductionRecordIterator

private theorem bind_returned {α β : Type} {act : Result α} {thenAct : α → Result β} {val : β}
    (returned : Std.bind act thenAct = ok val) : ∃ x, act = ok x ∧ thenAct x = ok val := by
  cases act with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis effect continuation => simp at returned
  | div => simp at returned

private theorem suffix_length (state : DataRecords) :
    (state.data.drop state.offset).val.length = state.data.val.length - state.offset.val := by
  simp [Slice.drop]

private theorem declared_can_advance (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (item : Item) (count : Usize)
    (parsed : DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize = ok (item, count)) :
    0 < count.val ∧ state.offset.val + count.val ≤ state.data.val.length := by
  have length := suffix_length state
  have bounds := ProductionConsumption.bounds_on_return _ _ _ count item (by omega) parsed
  omega

def ReturnBounds (before after : DataRecords) (item : Option Item) : Prop :=
  after.data = before.data ∧ after.msb_first = before.msb_first ∧
  before.offset.val ≤ after.offset.val ∧ after.offset.val ≤ before.data.val.length ∧
  match item with
  | none => after.offset.val = before.data.val.length
  | some _ => before.offset.val < after.offset.val

private theorem yielded_bounds {state after : DataRecords} {offset : Usize} {item : Item}
    {found : Option Item} (progress : state.offset.val < offset.val)
    (fits : offset.val ≤ state.data.val.length)
    (returned : ok (some item, { state with offset := offset }) = ok (found, after)) :
    ReturnBounds state after found := by
  have equal := Result.ok_injective returned
  have itemEq : some item = found := congrArg Prod.fst equal
  have stateEq : { state with offset := offset } = after := congrArg Prod.snd equal
  rw [← itemEq, ← stateEq]
  exact ⟨rfl, rfl, Nat.le_of_lt progress, fits, progress⟩

set_option maxHeartbeats 1000000 in
theorem next_return_bounds (before after : DataRecords) (item : Option Item)
    (valid : before.offset.val ≤ before.data.val.length)
    (returned : next before = ok (item, after)) :
    ReturnBounds before after item := by
  unfold next at returned
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1] at returned
  by_cases inside : before.offset.val < before.data.val.length
  · have range : before.offset.val ≤ before.data.val.length := by omega
    simp only [UScalar.lt_equiv, Slice.len_val, inside, ite_true, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at returned
    obtain ⟨dif, _, afterDif⟩ := bind_returned returned
    obtain ⟨special, _, afterSpecial⟩ := bind_returned afterDif
    cases special with
    | false =>
      simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get, range] at afterSpecial
      obtain ⟨⟨record, used⟩, parsed, afterParse⟩ := bind_returned afterSpecial
      obtain ⟨offset, summed, afterAdd⟩ := bind_returned afterParse
      have bounds := declared_can_advance before inside record used parsed
      have sum := sum_returned summed
      exact yielded_bounds (by omega) (by omega) afterAdd
    | true =>
      simp only [ite_true] at afterSpecial
      obtain ⟨function, _, afterFunction⟩ := bind_returned afterSpecial
      cases function with
      | ManufacturerSpecific | MoreRecordsFollow =>
        simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get, range] at afterFunction
        obtain ⟨⟨record, _⟩, _, afterParse⟩ := bind_returned afterFunction
        exact yielded_bounds (by simpa only [Slice.len_val] using inside) (by simp only [Slice.len_val, le_refl]) afterParse
      | GlobalReadoutRequest =>
        simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get, range] at afterFunction
        obtain ⟨offset, summed, afterAdd⟩ := bind_returned afterFunction
        obtain ⟨⟨record, _⟩, _, afterParse⟩ := bind_returned afterAdd
        have one : (1#usize).val = 1 := rfl
        have sum := sum_returned summed
        exact yielded_bounds (by omega) (by omega) afterParse
      | IdleFiller | Reserved =>
        obtain ⟨offset, summed, retried⟩ := bind_returned afterFunction
        have one : (1#usize).val = 1 := rfl
        have sum := sum_returned summed
        have smaller : offset.val > before.offset.val := by omega
        have retryFits : offset.val ≤ before.data.val.length := by omega
        have resumed := next_return_bounds { before with offset := offset } after item retryFits retried
        rcases resumed with ⟨data, order, lower, upper, finish⟩
        change offset.val ≤ after.offset.val at lower
        refine ⟨data, order, by omega, upper, ?_⟩
        cases item with
        | none => exact finish
        | some _ =>
          change offset.val < after.offset.val at finish
          exact Nat.lt_trans smaller finish
  · simp [inside] at returned
    obtain ⟨rfl, rfl⟩ := returned
    exact ⟨rfl, rfl, le_refl _, valid, by omega⟩
termination_by before.data.val.length - before.offset.val
decreasing_by
  all_goals omega

theorem ordinary_forwards (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (item : Item) (count : Usize)
    (parsed : DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize = ok (item, count)) :
    next state ⦃ fun (result, after) =>
      result = some item ∧ after.data = state.data ∧ after.msb_first = state.msb_first ∧
      after.offset.val = state.offset.val + count.val ∧
      state.offset.val < after.offset.val ∧ after.offset.val ≤ state.data.val.length ⦄ := by
  have bounds := declared_can_advance state inside item count parsed
  have fits : state.offset.val + count.val ≤ Usize.max := by
    have cap : state.data.val.length ≤ Usize.max := by scalar_tac
    omega
  have range : state.offset.val ≤ state.data.val.length := by omega
  unfold next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1]
  simp only [UScalar.lt_equiv, Slice.len_val, inside, ite_true, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
    DataInformationField.Insts.CoreConvertFromU8.from, special_flag]
  simp [ordinary, core.slice.index.SliceIndexRangeFromUsizeSlice.get, range, parsed]
  apply spec_bind (Usize.add_spec fits)
  intro offset exactSum
  have advance : state.offset.val < offset.val := by omega
  have limit : offset.val ≤ state.data.val.length := by omega
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, exactSum, advance, limit⟩

theorem error_recovery (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15)
    (error : DataRecordError) (count : Usize)
    (parsed : DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize = ok (.Err error, count)) :
    next state ⦃ fun (result, after) =>
      result = some (.Err error) ∧ after.data = state.data ∧ after.msb_first = state.msb_first ∧
      after.offset.val = state.offset.val + count.val ∧
      state.offset.val < after.offset.val ∧ after.offset.val ≤ state.data.val.length ⦄ :=
  ordinary_forwards state inside ordinary (.Err error) count parsed

theorem marker_forwards (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (byte : U8) (wire : state.data.val[state.offset.val] = byte)
    (marker : byte = 15#u8 ∨ byte = 31#u8 ∨ byte = 127#u8) (item : Item) (count : Usize)
    (parsed : DataRecord.parse (state.data.drop state.offset) state.msb_first 0#usize = ok (item, count)) :
    next state ⦃ fun (result, after) =>
      result = some item ∧ after.data = state.data ∧ after.msb_first = state.msb_first ∧
      after.offset.val = (if byte = 127#u8 then state.offset.val + 1 else state.data.val.length) ⦄ := by
  have range : state.offset.val ≤ state.data.val.length := by omega
  unfold next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1]
  simp only [UScalar.lt_equiv, Slice.len_val, inside, ite_true, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside, wire,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
    DataInformationField.Insts.CoreConvertFromU8.from, special_flag]
  rcases marker with manufacturer | more | global
  · rw [manufacturer]
    have kind : DataInformationField.special_function ⟨15#u8⟩ = ok .ManufacturerSpecific := rfl
    simp [kind, core.slice.index.SliceIndexRangeFromUsizeSlice.get, range, parsed, spec_ok]
  · rw [more]
    have kind : DataInformationField.special_function ⟨31#u8⟩ = ok .MoreRecordsFollow := rfl
    simp [kind, core.slice.index.SliceIndexRangeFromUsizeSlice.get, range, parsed, spec_ok]
  · rw [global]
    have kind : DataInformationField.special_function ⟨127#u8⟩ = ok .GlobalReadoutRequest := rfl
    simp [kind, core.slice.index.SliceIndexRangeFromUsizeSlice.get, range, parsed]
    have one : (1#usize).val = 1 := rfl
    have cap : state.data.val.length ≤ Usize.max := by scalar_tac
    apply spec_bind (Usize.add_spec (x := state.offset) (y := 1#usize) (by omega))
    intro offset exactSum
    simp [spec_ok, exactSum, one]

#print axioms marker_forwards

#print axioms ordinary_forwards
#print axioms error_recovery

end ProductionRecordIterator

namespace ProductionMetadataIterator

open ProductionRecordIterator

def StepResult (state : DataRecords) (item : Item) (count : Usize)
    (result : Option Item × DataRecords) : Prop :=
  result.1 = some item ∧ result.2.data = state.data ∧ result.2.msb_first = state.msb_first ∧
  result.2.offset.val = state.offset.val + count.val ∧ state.offset.val < result.2.offset.val ∧
  result.2.offset.val ≤ state.data.val.length

end ProductionMetadataIterator
