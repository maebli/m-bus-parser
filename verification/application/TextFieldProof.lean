import FieldDecode

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

def variableTextOutcome (wire : List U8) : core.result.Result Data DataRecordError → Prop :=
  match wire with
  | [] => (· = .Err .InsufficientData)
  | length :: payload => fun outcome =>
    if payload.length < length.val then outcome = .Err .InsufficientData
    else ∃ text : TextUnit, text.val = payload.take length.val ∧
      ∃ data : Data, outcome = .Ok data ∧ data.value = some (.Text text) ∧ data.size.val = 1 + length.val

private theorem text_length_widen (length : U8) :
    (UScalar.cast .Usize length).val = length.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  exact Nat.le_trans (by decide : 8 ≤ 32) System.Platform.le_numBits

private theorem text_extent (length : U8) :
    ∃ size : Usize, 1#usize + UScalar.cast .Usize length = ok size ∧ size.val = 1 + length.val := by
  have bounded : (1#usize : Usize).val + (UScalar.cast .Usize length).val ≤ Usize.max := by
    rw [text_length_widen]
    scalar_tac
  have verified := Usize.add_spec bounded
  cases returned : (1#usize + UScalar.cast .Usize length) with
  | ret size => exact ⟨size, rfl, by simpa [returned, text_length_widen] using verified⟩
  | vis effect continuation => simp [returned] at verified
  | div => simp [returned] at verified

theorem variable_length_text (input : Slice U8) (header : Option LongTplHeader)
    (text : ∀ length, input.val.head? = some length → length.val ≤ 191) :
    DataFieldCoding.parse .VariableLength input header ⦃ variableTextOutcome input.val ⦄ := by
  rcases wire : input.val with _ | ⟨length, payload⟩
  · simp [DataFieldCoding.parse, variableTextOutcome, wire, core.slice.Slice.is_empty, Slice.length, spec_ok]
  have textLength := text length (by simp [wire])
  have lower : 0#u8 ≤ length := by scalar_tac
  have upper : length ≤ 191#u8 := by scalar_tac
  obtain ⟨size, sizeReturned, sizeValue⟩ := text_extent length
  have reverseReturned : UScalar.cast .Usize length + 1#usize = ok size := by
    change UScalar.add _ _ = _
    unfold UScalar.add
    rw [Nat.add_comm]
    exact sizeReturned
  have nonempty : core.slice.Slice.is_empty input = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, wire]
  have firstByte : Slice.index_usize input 0#usize = ok length := by
    simp [Slice.index_usize, wire]
  simp only [DataFieldCoding.parse, nonempty, firstByte, bind_ok, Bool.false_eq_true, lower, upper, ite_true,
    ite_false, lift, sizeReturned]
  unfold core.slice.Slice.get
  change (do
    let result ← core.slice.index.SliceIndexRangeUsizeSlice.get ⟨1#usize, size⟩ input
    _) ⦃ variableTextOutcome (length :: payload) ⦄
  simp [core.slice.index.SliceIndexRangeUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    variableTextOutcome, Slice.length, UScalar.le_equiv, sizeValue, wire, List.slice,
    TextUnit.new, reverseReturned]
  by_cases enough : length.val ≤ payload.length
  · have available : 1 + length.val ≤ payload.length + 1 := by omega
    simp [available, Nat.not_lt.mpr enough, sizeValue, core.result.Result.Insts.CoreOpsTry.branch]
  · have unavailable : ¬ 1 + length.val ≤ payload.length + 1 := by omega
    simp [unavailable, Nat.lt_of_not_ge enough, core.result.Result.Insts.CoreOpsTry.branch]

#print axioms variable_length_text

end FieldDecode
