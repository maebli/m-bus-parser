import TextFieldProof
import IntegerFieldProof
import BcdFieldProof
import CalendarFieldProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

theorem noData (data : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .NoData data header ⦃ outcome =>
      outcome = .Ok { value := none, size := 0#usize } ⦄ := by
  exact (spec_ok _).2 rfl

theorem selectionForReadout (data : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .SelectionForReadout data header ⦃ outcome =>
      outcome = .Ok { value := none, size := 0#usize } ⦄ := by
  exact (spec_ok _).2 rfl

def specialOutcome (data : Slice U8) : SpecialFunctions → core.result.Result Data DataRecordError
  | .ManufacturerSpecific | .MoreRecordsFollow =>
    .Ok { value := some (.ManufacturerSpecific data), size := data.len }
  | .IdleFiller | .GlobalReadoutRequest => .Ok { value := none, size := 0#usize }
  | .Reserved => .Err (.DataInformationError .InvalidValueInformation)

theorem special (data : Slice U8) (header : Option LongTplHeader) (function : SpecialFunctions) :
    DataFieldCoding.parse (.SpecialFunctions function) data header ⦃ outcome =>
      outcome = specialOutcome data function ⦄ := by
  cases function <;> exact (spec_ok _).2 rfl

#print axioms noData
#print axioms selectionForReadout
#print axioms special
#print axioms fixedBinaryTruncated

noncomputable def expectedReal : List U8 → Result (core.result.Result Data DataRecordError)
  | a :: b :: c :: d :: _ => do
    let value ← core.f32.F32.from_le_bytes (Array.make 4#usize [a, b, c, d])
    let converted ← F64.Insts.CoreConvertFromF32.from value
    ok (.Ok ⟨some (.Number converted), 4#usize⟩)
  | _ => ok (.Err .InsufficientData)

theorem real32_value (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .Real32Bit input header = expectedReal input.val := by
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse, expectedReal, Slice.len, wire]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 < 4 := by omega
  simp [enough, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, wire,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.array.TryFromArrayCopySlice.try_from, Array.make]

theorem real32_success (input : Slice U8) (header : Option LongTplHeader) (field : Data)
    (accepted : DataFieldCoding.parse .Real32Bit input header = ok (.Ok field)) :
    4 ≤ input.val.length ∧ field.size = 4#usize := by
  rw [real32_value] at accepted
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;>
    simp [wire, expectedReal] at accepted
  refine ⟨by simp, ?_⟩
  cases decoded : core.f32.F32.from_le_bytes (Array.make 4#usize [a, b, c, d]) with
  | ret value =>
    cases widened : F64.Insts.CoreConvertFromF32.from value with
    | ret number =>
      simp [decoded, widened] at accepted
      exact (congrArg Data.size accepted).symm
    | vis effect continuation => simp [decoded, widened] at accepted
    | div => simp [decoded, widened] at accepted
  | vis effect continuation => simp [decoded] at accepted
  | div => simp [decoded] at accepted

#print axioms real32_value
#print axioms real32_success

def reservedVariableLength (length : U8) : Prop :=
  (202 ≤ length.val ∧ length.val ≤ 207) ∨
  (218 ≤ length.val ∧ length.val ≤ 223) ∨ 247 ≤ length.val

private theorem reserved_literal_245 : (245#8#uscalar : U8).val = 245 := rfl
private theorem reserved_literal_246 : (246#8#uscalar : U8).val = 246 := rfl

set_option maxHeartbeats 2000000 in
theorem variable_length_reserved (input : Slice U8) (header : Option LongTplHeader) (length : U8)
    (payload : List U8) (wire : input.val = length :: payload) (reserved : reservedVariableLength length) :
    DataFieldCoding.parse .VariableLength input header ⦃ result =>
      result = .Err (.DataInformationError (.Unimplemented (toStr "Variable length parsing for reserved length values"))) ⦄ := by
  have lower : 0#u8 ≤ length := by scalar_tac
  have notText : ¬ length ≤ 191#u8 := by
    rcases reserved with h | h | h <;> scalar_tac
  have nonempty : core.slice.Slice.is_empty input = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, wire]
  have firstByte : Slice.index_usize input 0#usize = ok length := by
    simp [Slice.index_usize, wire]
  simp only [DataFieldCoding.parse, nonempty, firstByte, bind_ok, Bool.false_eq_true, lower, notText, ite_true, ite_false]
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

def binaryLvarWidth (marker : Nat) : Option Nat :=
  if 224 ≤ marker ∧ marker ≤ 239 then some (marker - 224)
  else if 240 ≤ marker ∧ marker ≤ 244 then some (4 * (marker - 236))
  else if marker = 245 then some 48
  else if marker = 246 then some 64
  else none

private noncomputable def lvarIntegerAt (input : Slice U8) (width : Usize) :
    Result (core.result.Result Data DataRecordError) := do
  let stop ← 1#usize + width
  let payload ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) input ⟨1#usize, stop⟩
  let checked ← core.option.Option.ok_or payload DataRecordError.InsufficientData
  let control ← core.result.Result.Insts.CoreOpsTry.branch checked
  match control with
  | .Continue bytes =>
    let outcome ← integer_to_value_internal bytes width
    match outcome with
    | .Ok decoded =>
      let total ← decoded.size + 1#usize
      ok (.Ok { decoded with size := total })
    | .Err _ => ok outcome
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Data
      (core.convert.FromSame DataRecordError) residual

private theorem lvar_widen (length : U8) :
    (UScalar.cast .Usize length).val = length.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  exact Nat.le_trans (by decide : 8 ≤ 32) System.Platform.le_numBits

private theorem lvar_sub (left right : U8) (fits : right.val ≤ left.val) :
    ∃ difference, left - right = ok difference ∧ difference.val = left.val - right.val := by
  have checked := U8.sub_spec fits
  cases returned : left - right with
  | ret value =>
    rw [returned, spec_ok] at checked
    exact ⟨value, rfl, checked.1⟩
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

private theorem lvar_mul (left right : Usize) (fits : left.val * right.val ≤ Usize.max) :
    ∃ product, left * right = ok product ∧ product.val = left.val * right.val := by
  have checked := Usize.mul_spec fits
  cases returned : left * right with
  | ret value => exact ⟨value, rfl, by simpa [returned] using checked⟩
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

set_option maxHeartbeats 2500000 in
private theorem binary_lvar_dispatch (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload)
    (width : Usize) (selected : binaryLvarWidth marker.val = some width.val) :
    DataFieldCoding.parse .VariableLength input header = lvarIntegerAt input width := by
  have nonempty : core.slice.Slice.is_empty input = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, wire]
  have firstByte : Slice.index_usize input 0#usize = ok marker := by
    simp [Slice.index_usize, wire]
  have markerBounds : 224 ≤ marker.val ∧ marker.val ≤ 246 := by
    unfold binaryLvarWidth at selected
    split at selected
    · omega
    · split at selected
      · omega
      · split at selected
        · omega
        · split at selected
          · omega
          · simp at selected
  have low : 0#u8 ≤ marker := by scalar_tac
  have afterText : ¬ marker ≤ 191#u8 := by scalar_tac
  have positive : 192#u8 ≤ marker := by scalar_tac
  have afterPositive : ¬ marker ≤ 201#u8 := by scalar_tac
  have negative : 208#u8 ≤ marker := by scalar_tac
  have afterNegative : ¬ marker ≤ 217#u8 := by scalar_tac
  have binary : 224#u8 ≤ marker := by scalar_tac
  simp only [DataFieldCoding.parse, nonempty, firstByte, bind_ok, Bool.false_eq_true, ite_false, ite_true,
    low, afterText, positive, afterPositive, negative, afterNegative, binary]
  unfold binaryLvarWidth at selected
  split at selected
  · rename_i bounds
    have maxWidth : marker ≤ 239#u8 := by scalar_tac
    obtain ⟨difference, sub, value⟩ := lvar_sub marker 224#u8 (by scalar_tac)
    have normalized : UScalar.cast .Usize difference = width := by
      apply UScalar.eq_of_val_eq
      simpa [lvar_widen, value] using selected
    simp only [maxWidth, ite_true, sub, bind_ok, lift, normalized]
    unfold lvarIntegerAt
    rfl
  · rename_i notShort
    have afterShort : ¬ marker ≤ 239#u8 := by scalar_tac
    have upperRange : 240#u8 ≤ marker := by scalar_tac
    simp only [afterShort, ite_false, upperRange, ite_true]
    split at selected
    · rename_i bounds
      have maxWidth : marker ≤ 244#u8 := by scalar_tac
      obtain ⟨difference, sub, value⟩ := lvar_sub marker 236#u8 (by scalar_tac)
      have fits : (4#usize : Usize).val * (UScalar.cast .Usize difference).val ≤ Usize.max := by
        rw [lvar_widen, value]
        scalar_tac
      obtain ⟨product, mul, productValue⟩ := lvar_mul 4#usize (UScalar.cast .Usize difference) fits
      have normalized : product = width := by
        apply UScalar.eq_of_val_eq
        simpa [productValue, lvar_widen, value] using selected
      simp only [maxWidth, ite_true, sub, bind_ok, lift, mul, normalized]
      unfold lvarIntegerAt
      rfl
    · rename_i notMedium
      have afterMedium : ¬ marker ≤ 244#u8 := by scalar_tac
      simp only [afterMedium, ite_false]
      split at selected
      · rename_i markerValue
        have mark : marker = (245#8#uscalar : U8) := by apply UScalar.eq_of_val_eq; exact markerValue
        have exactWidth : width = 48#usize := by apply UScalar.eq_of_val_eq; simpa using selected.symm
        subst marker
        subst width
        unfold lvarIntegerAt
        rfl
      · split at selected
        · rename_i markerValue
          have mark : marker = (246#8#uscalar : U8) := by apply UScalar.eq_of_val_eq; exact markerValue
          have exactWidth : width = 64#usize := by apply UScalar.eq_of_val_eq; simpa using selected.symm
          subst marker
          subst width
          unfold lvarIntegerAt
          rfl
        · simp at selected

noncomputable def expectedBinaryLvar (payload : List U8) (width total : Usize) :
    Result (core.result.Result Data DataRecordError) := do
  let outcome ← expectedInteger (payload.take width.val) width
  match outcome with
  | .Ok value => ok (.Ok { value with size := total })
  | .Err error => ok (.Err error)

private theorem lvar_add_extent (width : Usize) (bounded : width.val ≤ 64) :
    ∃ total : Usize, width + 1#usize = ok total ∧ total.val = width.val + 1 := by
  have verified := Usize.add_spec (x := width) (y := 1#usize) (by scalar_tac)
  cases returned : width + 1#usize with
  | ret total => exact ⟨total, rfl, by simpa [returned] using verified⟩
  | vis effect continuation => simp [returned] at verified
  | div => simp [returned] at verified

private theorem binary_lvar_width_bound (marker : Nat) (width : Usize)
    (selected : binaryLvarWidth marker = some width.val) : width.val ≤ 64 := by
  unfold binaryLvarWidth at selected
  split at selected
  · simp at selected
    omega
  · split at selected
    · simp at selected
      omega
    · split at selected
      · simp at selected
        omega
      · split at selected <;> simp_all

private theorem lvar_integer_at (input : Slice U8) (marker : U8) (payload : List U8)
    (wire : input.val = marker :: payload) (width total : Usize)
    (sizeAdded : width + 1#usize = ok total) (sizeValue : total.val = width.val + 1) :
    lvarIntegerAt input width = expectedBinaryLvar payload width total := by
  have rangeEnd : 1#usize + width = ok total := by
    change UScalar.add _ _ = _
    unfold UScalar.add
    rw [Nat.add_comm]
    exact sizeAdded
  unfold lvarIntegerAt expectedBinaryLvar
  simp only [rangeEnd, bind_ok]
  unfold core.slice.Slice.get
  change (do
    let bytes ← core.slice.index.SliceIndexRangeUsizeSlice.get ⟨1#usize, total⟩ input
    _) = _
  by_cases enough : width.val ≤ payload.length
  · simp [core.slice.index.SliceIndexRangeUsizeSlice.get, Slice.length, UScalar.le_equiv, sizeValue, wire,
      List.slice, enough, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      integer_conversion, expectedInteger, sizeAdded]
  · have short := Nat.lt_of_not_ge enough
    have unavailable : ¬ width.val + 1 ≤ payload.length + 1 := by omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, Slice.length, UScalar.le_equiv, sizeValue, wire,
      unavailable, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, expectedInteger, short]

theorem variable_length_binary (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload)
    (width : Usize) (selected : binaryLvarWidth marker.val = some width.val) :
    ∃ total : Usize, total.val = width.val + 1 ∧
      DataFieldCoding.parse .VariableLength input header = expectedBinaryLvar payload width total := by
  obtain ⟨total, added, sizeValue⟩ := lvar_add_extent width (binary_lvar_width_bound marker.val width selected)
  exact ⟨total, sizeValue, (binary_lvar_dispatch input header marker payload wire width selected).trans
    (lvar_integer_at input marker payload wire width total added sizeValue)⟩

#print axioms variable_length_binary


theorem variable_length_binary_truncated (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload)
    (width : Usize) (selected : binaryLvarWidth marker.val = some width.val)
    (short : payload.length < width.val) :
    DataFieldCoding.parse .VariableLength input header = ok (.Err .InsufficientData) := by
  obtain ⟨total, _, decoded⟩ := variable_length_binary input header marker payload wire width selected
  simpa [expectedBinaryLvar, expectedInteger, short] using decoded

#print axioms variable_length_binary_truncated


def bcdLvarSpec (marker : Nat) : Option (Nat × Bool) :=
  if 192 ≤ marker ∧ marker ≤ 201 then some (marker - 192, false)
  else if 208 ≤ marker ∧ marker ≤ 217 then some (marker - 208, true)
  else none

def bcdLvarSign (negative : Bool) : I32 :=
  if negative then (-1)#i32 else 1#i32

private noncomputable def bcdLvarAt (input : Slice U8) (width digits : Usize)
    (sign : I32) (header : Option LongTplHeader) : Result (core.result.Result Data DataRecordError) := do
  let stop ← 1#usize + width
  let payload ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) input ⟨1#usize, stop⟩
  let checked ← core.option.Option.ok_or payload DataRecordError.InsufficientData
  let control ← core.result.Result.Insts.CoreOpsTry.branch checked
  match control with
  | .Continue bytes =>
    let outcome ← bcd_with_header bytes digits sign header
    match outcome with
    | .Ok decoded =>
      let total ← decoded.size + 1#usize
      ok (.Ok { decoded with size := total })
    | .Err _ => ok outcome
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Data
      (core.convert.FromSame DataRecordError) residual

private theorem bcd_lvar_marker_bounds (marker width : Nat) (negative : Bool)
    (selected : bcdLvarSpec marker = some (width, negative)) :
    192 ≤ marker ∧ width ≤ 9 := by
  unfold bcdLvarSpec at selected
  split at selected
  · simp at selected
    omega
  · split at selected
    · simp at selected
      omega
    · simp at selected

private theorem bcd_lvar_dimensions (difference : U8) (width digits : Usize)
    (exactWidth : difference.val = width.val) (exactDigits : digits.val = 2 * width.val)
    (_bounded : width.val ≤ 9) :
    UScalar.cast .Usize difference = width ∧ 2#usize * width = ok digits := by
  have normalized : UScalar.cast .Usize difference = width := UScalar.eq_of_val_eq
    (by rw [lvar_widen, exactWidth])
  have fits : (2#usize : Usize).val * width.val ≤ Usize.max := by scalar_tac
  obtain ⟨count, computed, countValue⟩ := lvar_mul 2#usize width fits
  have countEq : count = digits := by apply UScalar.eq_of_val_eq; simpa [exactDigits] using countValue
  exact ⟨normalized, countEq ▸ computed⟩

set_option maxHeartbeats 1000000 in
private theorem bcd_lvar_dispatch (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload) (width digits : Usize)
    (negative : Bool) (selected : bcdLvarSpec marker.val = some (width.val, negative))
    (exactDigits : digits.val = 2 * width.val) :
    DataFieldCoding.parse .VariableLength input header = bcdLvarAt input width digits (bcdLvarSign negative) header := by
  have nonempty : core.slice.Slice.is_empty input = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, wire]
  have firstByte : Slice.index_usize input 0#usize = ok marker := by simp [Slice.index_usize, wire]
  have ⟨markerLower, bounded⟩ := bcd_lvar_marker_bounds marker.val width.val negative selected
  have low : 0#u8 ≤ marker := by scalar_tac
  have afterText : ¬ marker ≤ 191#u8 := by scalar_tac
  have positive : 192#u8 ≤ marker := by scalar_tac
  simp only [DataFieldCoding.parse, nonempty, firstByte, bind_ok, Bool.false_eq_true, ite_false, ite_true,
    low, afterText, positive]
  unfold bcdLvarSpec at selected
  split at selected
  · rename_i bounds
    have upper : marker ≤ 201#u8 := by scalar_tac
    simp at selected
    obtain ⟨widthValue, isPositive⟩ := selected
    subst negative
    obtain ⟨difference, sub, value⟩ := lvar_sub marker 192#u8 (by scalar_tac)
    obtain ⟨widened, multiplied⟩ := bcd_lvar_dimensions difference width digits (by simpa [value] using widthValue)
      exactDigits bounded
    simp only [upper, ite_true, sub, bind_ok, lift, widened, multiplied]
    unfold bcdLvarAt bcdLvarSign
    rfl
  · rename_i notPositive
    split at selected
    · rename_i bounds
      have afterPositive : ¬ marker ≤ 201#u8 := by scalar_tac
      have lower : 208#u8 ≤ marker := by scalar_tac
      have upper : marker ≤ 217#u8 := by scalar_tac
      simp at selected
      obtain ⟨widthValue, isNegative⟩ := selected
      subst negative
      obtain ⟨difference, sub, value⟩ := lvar_sub marker 208#u8 (by scalar_tac)
      obtain ⟨widened, multiplied⟩ := bcd_lvar_dimensions difference width digits (by simpa [value] using widthValue)
        exactDigits bounded
      simp only [afterPositive, lower, upper, ite_true, ite_false, sub, bind_ok, lift, widened, multiplied]
      unfold bcdLvarAt bcdLvarSign
      rfl
    · simp at selected


def bcdLvarBytes (payload : List U8) (width : Usize) : Slice U8 :=
  .from (payload.take width.val) (by scalar_tac)

noncomputable def expectedBcdLvar (payload : List U8) (width digits : Usize)
    (sign : I32) (lsbOrder : Bool) : Result (core.result.Result Data DataRecordError) :=
  if width.val ≤ payload.length then do
    let outcome ← bcd_to_value_internal (bcdLvarBytes payload width) digits sign lsbOrder
    match outcome with
    | .Ok body =>
      let total ← body.size + 1#usize
      ok (.Ok { body with size := total })
    | .Err error => ok (.Err error)
  else ok (.Err .InsufficientData)

private theorem bcd_with_header_result (payload : Slice U8) (digits : Usize)
    (sign : I32) (header : Option LongTplHeader) :
    bcd_with_header payload digits sign header = bcd_to_value_internal payload digits sign (bcdLsbOrder header) := by
  cases header <;> simp [bcd_with_header, bcdLsbOrder, core.option.Option.is_some_and,
    bcd_with_header.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LongTplHeaderBool.call_once]

private theorem bcd_lvar_at (input : Slice U8) (marker : U8) (payload : List U8)
    (wire : input.val = marker :: payload) (width digits : Usize) (bounded : width.val ≤ 9)
    (sign : I32) (header : Option LongTplHeader) :
    bcdLvarAt input width digits sign header = expectedBcdLvar payload width digits sign (bcdLsbOrder header) := by
  obtain ⟨total, added, sizeValue⟩ := lvar_add_extent width (by omega)
  have rangeEnd : 1#usize + width = ok total := by
    change UScalar.add _ _ = _
    unfold UScalar.add
    rw [Nat.add_comm]
    exact added
  unfold bcdLvarAt expectedBcdLvar
  simp only [rangeEnd, bind_ok]
  unfold core.slice.Slice.get
  change (do
    let bytes ← core.slice.index.SliceIndexRangeUsizeSlice.get ⟨1#usize, total⟩ input
    _) = _
  by_cases enough : width.val ≤ payload.length
  · have available : width.val + 1 ≤ payload.length + 1 := by omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, Slice.length, UScalar.le_equiv, sizeValue, wire,
      List.slice, available, enough, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bcd_with_header_result, bcdLvarBytes]
    congr 1
    funext result
    cases result <;> rfl
  · have unavailable : ¬ width.val + 1 ≤ payload.length + 1 := by omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, Slice.length, UScalar.le_equiv, sizeValue, wire,
      unavailable, enough, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem variable_length_bcd (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload) (width : Usize)
    (negative : Bool) (selected : bcdLvarSpec marker.val = some (width.val, negative)) :
    ∃ digits : Usize, digits.val = 2 * width.val ∧
      DataFieldCoding.parse .VariableLength input header =
        expectedBcdLvar payload width digits (bcdLvarSign negative) (bcdLsbOrder header) := by
  have bounded := (bcd_lvar_marker_bounds marker.val width.val negative selected).2
  have fits : (2#usize : Usize).val * width.val ≤ Usize.max := by scalar_tac
  obtain ⟨digits, _, countValue⟩ := lvar_mul 2#usize width fits
  have exactDigits : digits.val = 2 * width.val := by simpa using countValue
  exact ⟨digits, exactDigits,
    (bcd_lvar_dispatch input header marker payload wire width digits negative selected exactDigits).trans
      (bcd_lvar_at input marker payload wire width digits bounded (bcdLvarSign negative) header)⟩

theorem variable_length_bcd_truncated (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload) (width : Usize)
    (negative : Bool) (selected : bcdLvarSpec marker.val = some (width.val, negative))
    (short : payload.length < width.val) :
    DataFieldCoding.parse .VariableLength input header = ok (.Err .InsufficientData) := by
  obtain ⟨digits, _, decoded⟩ := variable_length_bcd input header marker payload wire width negative selected
  simpa [expectedBcdLvar, Nat.not_le_of_lt short] using decoded

#print axioms variable_length_bcd
#print axioms variable_length_bcd_truncated


def bcdLvarFastAgrees (payload : List U8) (lsbOrder : Bool) (width : Nat)
    (sign : Int) (number : U64 → I32 → F64) (decoded : core.result.Result Data DataRecordError) : Prop :=
  ∃ body, BcdMagnitude.fastAgrees payload lsbOrder width sign number body ∧
    match body with
    | .Err error => decoded = .Err error
    | .Ok field => ∃ result : Data, decoded = .Ok result ∧
        result.value = field.value ∧ result.size.val = width + 1

theorem variable_length_bcd_fast (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload) (width : Usize)
    (negative : Bool) (selected : bcdLvarSpec marker.val = some (width.val, negative))
    (fast : width.val ≤ 7) (number : U64 → I32 → F64)
    (convert : ∀ magnitude sign, bcd_number_to_float magnitude sign = ok (number magnitude sign)) :
    DataFieldCoding.parse .VariableLength input header
      ⦃ bcdLvarFastAgrees payload (bcdLsbOrder header) width.val (bcdLvarSign negative).val number ⦄ := by
  obtain ⟨digits, exactDigits, decoded⟩ := variable_length_bcd input header marker payload wire width negative selected
  rw [decoded]
  unfold expectedBcdLvar
  by_cases enough : width.val ≤ payload.length
  · rw [ite_eq_left enough]
    have safeSign : bcdLvarSign negative ≠ IScalar.min .I32 := by
      cases negative <;> simp only [bcdLvarSign, Bool.false_eq_true, ite_true, ite_false] <;> scalar_tac
    have checkedBody := BcdMagnitude.fast_correct (bcdLvarBytes payload width) digits (bcdLvarSign negative)
      (bcdLsbOrder header) (by omega) (by omega) safeSign number convert
    have byteCount : digits.val / 2 = width.val := by omega
    have segment : (bcdLvarBytes payload width).val = payload.take width.val := by simp [bcdLvarBytes]
    have sameLength : (payload.take width.val).length = width.val := by simp [Nat.min_eq_left enough]
    apply spec_bind checkedBody
    intro body checked
    simp only [byteCount, segment, BcdMagnitude.fastAgrees, sameLength, le_refl, ite_true, List.take_take,
      Nat.min_self] at checked
    cases body with
    | Err error =>
      apply (spec_ok _).2
      exact ⟨.Err error, by simpa [BcdMagnitude.fastAgrees, enough] using checked, rfl⟩
    | Ok field =>
      obtain ⟨magnitude, digitSign, effectiveSign, found, signed, count, value⟩ := checked
      have fieldWidth : field.size = width := UScalar.eq_of_val_eq count
      obtain ⟨total, added, sizeValue⟩ := lvar_add_extent width (by omega)
      simp only [fieldWidth, added, bind_ok, spec_ok]
      exact ⟨.Ok field, by
        simp only [BcdMagnitude.fastAgrees, enough, ite_true]
        exact ⟨magnitude, digitSign, effectiveSign, found, signed, count, value⟩,
        _, rfl, rfl, sizeValue⟩
  · rw [ite_eq_right enough, spec_ok]
    exact ⟨.Err .InsufficientData, by simp [BcdMagnitude.fastAgrees, enough], rfl⟩

theorem variable_length_bcd_floating (input : Slice U8) (header : Option LongTplHeader)
    (marker : U8) (payload : List U8) (wire : input.val = marker :: payload) (width : Usize)
    (negative : Bool) (selected : bcdLvarSpec marker.val = some (width.val, negative))
    (large : 8 ≤ width.val) (enough : width.val ≤ payload.length) :
    ∃ digits : Usize, digits.val = 2 * width.val ∧
      DataFieldCoding.parse .VariableLength input header = (do
        let outcome ← bcd_to_value_floating (bcdLvarBytes payload width) digits (bcdLvarSign negative) (bcdLsbOrder header)
        match outcome with
        | .Ok body =>
          let total ← body.size + 1#usize
          ok (.Ok { body with size := total })
        | .Err error => ok (.Err error)) := by
  obtain ⟨digits, exactDigits, decoded⟩ := variable_length_bcd input header marker payload wire width negative selected
  have route := BcdMagnitude.floating_route (bcdLvarBytes payload width) digits (bcdLvarSign negative)
    (bcdLsbOrder header) (Or.inl (by omega))
  exact ⟨digits, exactDigits, by simpa [expectedBcdLvar, enough, route] using decoded⟩

#print axioms variable_length_bcd_fast
#print axioms variable_length_bcd_floating

end FieldDecode
