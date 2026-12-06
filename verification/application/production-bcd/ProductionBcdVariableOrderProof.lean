import ProductionBcdFloatingProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def bodyAgrees (bytes : List U8) (width : Nat) (sign : I32) (order : Bool)
    (out : core.result.Result Data DataRecordError) : Prop :=
  if width ≤ 7 then fastAgrees bytes order width sign.val out
  else floatingAgrees bytes (2 * width) order sign.val out

def variableAgrees (input : List U8) (width : Nat) (sign : I32) (order : Bool)
    (out : core.result.Result Data DataRecordError) : Prop :=
  if width + 1 ≤ input.length then
    ∃ result, bodyAgrees (input.tail.take width) width sign order result ∧
      match result, out with
      | .Err e, .Err e' => e = e'
      | .Ok d, .Ok d' => d'.value = d.value ∧ d'.size.val = width + 1
      | _, _ => False
  else out = .Err .InsufficientData

private theorem body_size (bytes : List U8) (width : Nat) (sign : I32) (order : Bool) (d : Data)
    (enough : bytes.length = width) (decoded : bodyAgrees bytes width sign order (.Ok d)) :
    d.size.val = width := by
  unfold bodyAgrees at decoded
  split at decoded
  · simp only [fastAgrees, enough, Nat.le_refl, ↓reduceIte] at decoded
    obtain ⟨_, _, _, _, _, size, _⟩ := decoded
    exact size
  · have size : (2 * width + 1) / 2 = width := by omega
    simp only [floatingAgrees, size, enough, Nat.le_refl, ↓reduceIte] at decoded
    split at decoded
    · contradiction
    · obtain ⟨_, actual, equal, _, extent, _⟩ := decoded
      cases equal
      exact extent

private def variableBranch (input : Slice U8) (byte base : U8) (sign : I32) (order : Bool) :
    Result (core.result.Result Data DataRecordError) := do
  let length ← byte - base
  let i ← lift (UScalar.cast .Usize length)
  let i1 ← 1#usize + i
  let o1 ←
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) input { start := 1#usize, «end» := i1 }
  let r1 ←
    core.option.Option.ok_or o1
      variable_user_data.DataRecordError.InsufficientData
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let i2 ← lift (UScalar.cast .Usize length)
    let i3 ← 2#usize * i2
    let r2 ←
      data_information.bcd_to_value_internal val1 i3 sign order
    match r2 with
    | core.result.Result.Ok d =>
      let i4 ← d.size + 1#usize
      ok (core.result.Result.Ok { d with size := i4 })
    | core.result.Result.Err _ => ok r2
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      data_information.Data (core.convert.FromSame
      variable_user_data.DataRecordError) residual

private theorem variable_branch_correct (input : Slice U8) (byte base : U8) (sign : I32) (order : Bool)
    (low : base.val ≤ byte.val) (short : byte.val - base.val ≤ 9)
    (signed : sign = 1#i32 ∨ sign.val = -1) :
    variableBranch input byte base sign order
      ⦃ variableAgrees input.val (byte.val - base.val) sign order ⦄ := by
  unfold variableBranch
  step as ⟨length, len⟩
  have exactWidth : length.val = byte.val - base.val := len
  let width := byte.val - base.val
  have castWidth : (UScalar.cast .Usize length).val = width := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · exact exactWidth
    · have h : length.val < 256 := by scalar_tac
      change length.val < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  simp only [lift, bind_ok]
  step as ⟨last, lastVal⟩
  have endValue : last.val = width + 1 := by simp [lastVal, castWidth, Nat.add_comm]
  have interval : 1#usize ≤ last := by change 1 ≤ last.val; omega
  by_cases fits : width + 1 ≤ input.val.length
  · have full : last ≤ input.length := by change last.val ≤ input.val.length; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, interval, full,
      and_self, ↓reduceIte, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨digits, digitsVal⟩
    have digitCount : digits.val = 2 * width := by simpa [castWidth] using digitsVal
    let segment : Slice U8 := .from (input.val.slice 1 last.val) (by scalar_tac)
    have segmentBytes : segment.val = input.val.tail.take width := by
      simp [segment, List.slice, endValue]
    have segmentWidth : segment.val.length = width := by
      rw [segmentBytes]; simp; omega
    apply spec_bind (decoder_correct segment digits sign order signed)
    intro decoded checked
    have resultCorrect : bodyAgrees segment.val width sign order decoded := by
      by_cases fast : width ≤ 7
      · have small : 2 * width ≤ 15 := by omega
        simpa [bodyAgrees, fast, digitCount, small] using checked
      · have large : ¬ 2 * width ≤ 15 := by omega
        simpa [bodyAgrees, fast, digitCount, large] using checked
    unfold variableAgrees
    change _ ⦃ out => if width + 1 ≤ input.val.length then _ else _ ⦄
    simp only [fits, ↓reduceIte]
    cases decoded with
    | Err err =>
      apply (spec_ok _).2
      exact ⟨.Err err, segmentBytes ▸ resultCorrect, rfl⟩
    | Ok d =>
      have size := body_size segment.val width sign order d segmentWidth resultCorrect
      step as ⟨count, newSize⟩
      exact ⟨.Ok d, segmentBytes ▸ resultCorrect, rfl, by simp [newSize, size, width]⟩
  · have missing : ¬ last ≤ input.length := by change ¬ last.val ≤ input.val.length; omega
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, missing,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, variableAgrees, fits, width, spec_ok] at *

private theorem variable_select (input : Slice U8) (byte : U8) (order : Bool)
    (first : input.val.head? = some byte)
    (bcd : 192 ≤ byte.val ∧ byte.val ≤ 201 ∨ 208 ≤ byte.val ∧ byte.val ≤ 217) :
    DataFieldCoding.parse_with_order .VariableLength input order =
      if byte.val ≤ 201 then variableBranch input byte 192#u8 1#i32 order
      else variableBranch input byte 208#u8 (-1)#i32 order := by
  have lower : 0#u8 ≤ byte := by scalar_tac
  have numeric : ¬ byte ≤ 191#u8 := by change ¬ byte.val ≤ 191; omega
  simp only [DataFieldCoding.parse_with_order, m_bus_application_layer.core.slice.Slice.first, first, bind_ok,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lower, numeric, ↓reduceIte]
  rcases bcd with positive | negative
  · have firstBound : 192#u8 ≤ byte := positive.1
    have lastBound : byte ≤ 201#u8 := positive.2
    simp [firstBound, lastBound, positive.2, variableBranch]
    rfl
  · have firstBound : 192#u8 ≤ byte := by change 192 ≤ byte.val; omega
    have after : ¬ byte ≤ 201#u8 := by change ¬ byte.val ≤ 201; omega
    have negFirst : 208#u8 ≤ byte := negative.1
    have negLast : byte ≤ 217#u8 := negative.2
    have later : ¬ byte.val ≤ 201 := by omega
    simp [firstBound, after, negFirst, negLast, later, variableBranch]
    rfl

theorem variable_ordered (input : Slice U8) (order : Bool) (byte : U8)
    (first : input.val.head? = some byte)
    (bcd : 192 ≤ byte.val ∧ byte.val ≤ 201 ∨ 208 ≤ byte.val ∧ byte.val ≤ 217) :
    DataFieldCoding.parse_with_order .VariableLength input order ⦃ out =>
      if byte.val ≤ 201 then variableAgrees input.val (byte.val - 192) 1#i32 order out
      else variableAgrees input.val (byte.val - 208) (-1)#i32 order out ⦄ := by
  rw [variable_select input byte order first bcd]
  by_cases positive : byte.val ≤ 201
  · simp only [positive, ↓reduceIte]
    apply variable_branch_correct
    · change 192 ≤ byte.val; omega
    · change byte.val - 192 ≤ 9; omega
    · exact Or.inl rfl
  · simp only [positive, ↓reduceIte]
    apply variable_branch_correct
    · change 208 ≤ byte.val; omega
    · change byte.val - 208 ≤ 9; omega
    · right; scalar_tac

theorem missing_variable_ordered (input : Slice U8) (order : Bool) (empty : input.val = []) :
    DataFieldCoding.parse_with_order .VariableLength input order = ok (.Err .InsufficientData) := by
  simp [DataFieldCoding.parse_with_order, m_bus_application_layer.core.slice.Slice.first, empty,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end ProductionBcd
