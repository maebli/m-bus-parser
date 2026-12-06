import ProductionConsumption

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.variable_user_data

noncomputable section
namespace ProductionRecordIterator

abbrev next := DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next
abbrev Item := core.result.Result DataRecord DataRecordError

theorem sum_returned {left right total : Usize} (sum : left + right = ok total) :
    total.val = left.val + right.val := by
  have exactSum := UScalar.add_equiv left right
  rw [sum] at exactSum
  exact exactSum.2.1

theorem special_flag (field : DataInformationField) :
    field.is_special_function = ok (decide (field.data.val % 16 = 15)) := by
  have mask : field.data.val &&& 15 = field.data.val % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  simp [DataInformationField.is_special_function, lift]
  constructor
  · intro same
    simpa [mask] using congrArg UScalar.val same
  · intro same
    apply UScalar.eq_of_val_eq
    simpa [mask] using same

def Skipped (byte : U8) : Prop :=
  byte.val % 16 = 15 ∧
    (DataInformationField.special_function ⟨byte⟩ = ok .IdleFiller ∨
     DataInformationField.special_function ⟨byte⟩ = ok .Reserved)

theorem skip_one (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (skipped : Skipped state.data.val[state.offset.val]) (offset : Usize)
    (step : state.offset + 1#usize = ok offset) :
    next state = next { state with offset } := by
  unfold next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1 state]
  simp only [UScalar.lt_equiv, Slice.len_val, inside, ite_true, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
    DataInformationField.Insts.CoreConvertFromU8.from, special_flag, skipped.1, decide_true, step]
  rcases skipped.2 with idle | reserved
  · simp [idle]
  · simp [reserved]

theorem skip_prefix (prefixBytes rest : List U8) (state : DataRecords)
    (inside : state.offset.val ≤ state.data.val.length)
    (source : state.data.val.drop state.offset.val = prefixBytes ++ rest)
    (skipped : ∀ byte ∈ prefixBytes, Skipped byte) :
    ∃ offset : Usize, offset.val = state.offset.val + prefixBytes.length ∧
      offset.val ≤ state.data.val.length ∧ state.data.val.drop offset.val = rest ∧
      next state = next { state with offset } := by
  induction prefixBytes generalizing state with
  | nil => exact ⟨state.offset, by simp, inside, by simpa using source, rfl⟩
  | cons head tail ih =>
    have available : state.offset.val < state.data.val.length := by
      have len := congrArg List.length source
      simp only [List.length_drop, List.cons_append, List.length_cons] at len
      omega
    have headBytes := List.drop_eq_getElem_cons available
    rw [headBytes] at source
    obtain ⟨first, remaining⟩ := List.cons.inj source
    have one : (1#usize).val = 1 := rfl
    have fit : state.offset.val + (1#usize).val ≤ Usize.max := by
      have maximum := state.data.property
      omega
    have addition := Usize.add_spec (x := state.offset) (y := 1#usize) fit
    cases step : state.offset + 1#usize with
    | div => simp [step] at addition
    | vis _ _ => simp [step] at addition
    | ret incremented =>
      have count := sum_returned step
      rw [one] at count
      have skippedHead : Skipped state.data.val[state.offset.val] := first ▸ skipped head (by simp)
      obtain ⟨offset, exactOffset, fits, suffix, nextTail⟩ := ih {state with offset := incremented}
        (by simpa using (show incremented.val ≤ state.data.val.length by omega))
        (by simpa [count] using remaining) (fun byte member => skipped byte (by simp [member]))
      refine ⟨offset, ?_, fits, suffix, (skip_one state available skippedHead incremented step).trans nextTail⟩
      simp only [List.length_cons]
      change offset.val = incremented.val + tail.length at exactOffset
      omega

#print axioms skip_prefix

theorem skip_to_end (state : DataRecords) (valid : state.offset.val ≤ state.data.val.length)
    (skipped : ∀ byte ∈ state.data.val.drop state.offset.val, Skipped byte) :
    next state = ok (none, { state with offset := state.data.len }) := by
  obtain ⟨offset, count, _, _, nextAtEnd⟩ :=
    skip_prefix (state.data.val.drop state.offset.val) [] state valid (by simp) skipped
  have atEnd : offset = state.data.len := by
    apply UScalar.eq_of_val_eq
    simp only [List.length_drop] at count
    change offset.val = state.data.val.length
    omega
  rw [atEnd] at nextAtEnd
  rw [nextAtEnd]
  unfold next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1]
  simp

#print axioms skip_one
#print axioms skip_to_end

end ProductionRecordIterator
