import ProjectedBcd.Funs

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionFieldExtras

def reservedVariableLength (length : U8) : Prop :=
  (202 ≤ length.val ∧ length.val ≤ 207) ∨
  (218 ≤ length.val ∧ length.val ≤ 223) ∨ 247 ≤ length.val

private theorem reserved_literal_245 : (245#8#uscalar : U8).val = 245 := rfl
private theorem reserved_literal_246 : (246#8#uscalar : U8).val = 246 := rfl

set_option maxHeartbeats 2000000 in
theorem variable_length_reserved (input : Slice U8) (order : Bool) (length : U8)
    (payload : List U8) (wire : input.val = length :: payload) (reserved : reservedVariableLength length) :
    DataFieldCoding.parse_with_order .VariableLength input order ⦃ result =>
      result = .Err (.DataInformationError (.Unimplemented (toStr "Variable length parsing for reserved length values"))) ⦄ := by
  have lower : 0#u8 ≤ length := by scalar_tac
  have notText : ¬ length ≤ 191#u8 := by
    rcases reserved with h | h | h <;> scalar_tac
  have first : input.val.head? = some length := by simp [wire]
  simp only [DataFieldCoding.parse_with_order, m_bus_application_layer.core.slice.Slice.first, first, bind_ok,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lower, notText, ↓reduceIte]
  rcases reserved with h | h | h
  all_goals
    have c192 : 192 ≤ length.val := by omega
    have c201 : ¬ length.val ≤ 201 := by omega
    simp [UScalar.le_equiv, c192, c201]
  · have c208 : ¬ 208 ≤ length.val := by omega
    have c224 : ¬ 224 ≤ length.val := by omega
    have c240 : ¬ 240 ≤ length.val := by omega
    simp only [c208, c224, c240, ite_false]
    split
    · rw [reserved_literal_245] at h
      omega
    · rw [reserved_literal_246] at h
      omega
    · exact (spec_ok _).2 rfl
  · have c208 : 208 ≤ length.val := by omega
    have c217 : ¬ length.val ≤ 217 := by omega
    have c224 : ¬ 224 ≤ length.val := by omega
    have c240 : ¬ 240 ≤ length.val := by omega
    simp only [c208, c217, c224, c240, ite_true, ite_false]
    split
    · rw [reserved_literal_245] at h
      omega
    · rw [reserved_literal_246] at h
      omega
    · exact (spec_ok _).2 rfl
  · have c208 : 208 ≤ length.val := by omega
    have c217 : ¬ length.val ≤ 217 := by omega
    have c224 : 224 ≤ length.val := by omega
    have c239 : ¬ length.val ≤ 239 := by omega
    have c240 : 240 ≤ length.val := by omega
    have c244 : ¬ length.val ≤ 244 := by omega
    simp only [c208, c217, c224, c239, c240, c244, ite_true, ite_false]
    split
    · rw [reserved_literal_245] at h
      omega
    · rw [reserved_literal_246] at h
      omega
    · exact (spec_ok _).2 rfl

#print axioms variable_length_reserved

def textOutcome (bytes : List U8) (length : U8) (order : Bool)
    (out : core.result.Result Data DataRecordError) : Prop :=
  if length.val + 1 ≤ bytes.length then
    ∃ text : TextUnit, ∃ d : Data, out = .Ok d ∧ d.value = some (.Text text) ∧
      d.size.val = length.val + 1 ∧ text.bytes.val = (bytes.drop 1).take length.val ∧ text.msb_first = order
  else out = .Err .InsufficientData

theorem text_correct (input : Slice U8) (order : Bool) (length : U8) (first : input.val.head? = some length)
    (bounded : length.val ≤ 191) :
    DataFieldCoding.parse_with_order .VariableLength input order ⦃ textOutcome input.val length order ⦄ := by
  have lower : 0#u8 ≤ length := by scalar_tac
  have upper : length ≤ 191#u8 := bounded
  have castWidth : (UScalar.cast .Usize length).val = length.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    exact Nat.le_trans (by decide : 8 ≤ 32) System.Platform.le_numBits
  simp only [DataFieldCoding.parse_with_order, m_bus_application_layer.core.slice.Slice.first, first, bind_ok,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lower, upper, ↓reduceIte, lift]
  step as ⟨last, endEq⟩
  have endAt : last.val = length.val + 1 := by simp [endEq, castWidth, Nat.add_comm]
  have interval : 1#usize ≤ last := by change 1 ≤ last.val; omega
  by_cases fits : length.val + 1 ≤ input.val.length
  · have full : last ≤ input.length := by change last.val ≤ input.val.length; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, interval, full,
      and_self, ↓reduceIte, bind_ok,
      TextUnit.from_wire]
    step as ⟨size, sizeVal⟩
    simp only [textOutcome, fits, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, ?_, ?_, rfl⟩
    · simpa only [castWidth] using sizeVal
    · simp [List.slice, endAt]
  · have missing : ¬ last ≤ input.length := by change ¬ last.val ≤ input.val.length; omega
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, missing,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, textOutcome, fits, spec_ok]

#print axioms text_correct
end ProductionFieldExtras
