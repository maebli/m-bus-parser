import ProductionInteger.Funs

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

namespace ProductionWideInteger

def ordered (bytes : List U8) (msbFirst : Bool) := if msbFirst then bytes.reverse else bytes

private theorem byte_at (field : Slice U8) (index : Usize) (msbFirst : Bool)
    (inside : index.val < field.val.length) :
    proof_wide_byte field msbFirst index
      ⦃ value => (ordered field.val msbFirst)[index.val]? = some value ⦄ := by
  cases msbFirst
  · change Slice.index_usize field index ⦃ value => field.val[index.val]? = some value ⦄
    apply spec_mono (Slice.index_usize_spec field index inside)
    intro _ rfl
    simp [inside]
  · change (do
      let last ← field.len - 1#usize
      let mirrored ← last - index
      Slice.index_usize field mirrored) ⦃ value => field.val.reverse[index.val]? = some value ⦄
    apply spec_bind (Usize.sub_spec (by scalar_tac))
    rintro last ⟨lastEq, _⟩
    apply spec_bind (Usize.sub_spec (by scalar_tac))
    rintro mirrored ⟨mirroredEq, _⟩
    have indexEq : mirrored.val = field.val.length - 1 - index.val := by scalar_tac
    have bound : mirrored.val < field.val.length := by omega
    apply spec_mono (Slice.index_usize_spec field mirrored bound)
    intro _ rfl
    rw [List.getElem?_reverse inside, ← indexEq, getElem?_pos field.val mirrored.val bound]

def appendByte (negative : Bool) (value : Float) (byte : U8) : Float :=
  let digit := if negative then 255 - byte.val else byte.val
  value * 256.0 + digit.toUInt8.toFloat

private theorem inverted (byte : U8) : (~~~byte).val = 255 - byte.val := by
  change (~~~byte.bv).toNat = 255 - byte.bv.toNat
  rw [BitVec.toNat_not]

theorem fold_correct (field : Slice U8) (msbFirst negative : Bool) (count : Usize) (value : Float)
    (fits : count.val ≤ field.val.length) :
    proof_wide_fold field msbFirst count negative value ⦃ out =>
      out = ((ordered field.val msbFirst).take count.val).reverse.foldl (appendByte negative) value ⦄ := by
  generalize remainingEq : count.val = remaining
  induction remaining generalizing count value with
  | zero =>
    have empty : count = 0#usize := UScalar.eq_of_val_eq remainingEq
    rw [proof_wide_fold]
    simp [empty, spec_ok]
  | succ rest ih =>
    have nonempty : count ≠ 0#usize := by intro eq; simp [eq] at remainingEq
    rw [proof_wide_fold]
    simp only [nonempty, ↓reduceIte]
    step as ⟨index, indexVal, _⟩
    have idx : index.val = rest := by omega
    have inside : index.val < field.val.length := by omega
    apply spec_bind (byte_at field index msbFirst inside)
    intro byte fromWire
    let bytes := ordered field.val msbFirst
    have has : rest < bytes.length := by cases msbFirst <;> simp [bytes, ordered] <;> omega
    have atRest : bytes[rest] = byte := by
      rw [idx] at fromWire
      simpa [bytes, List.getElem?_eq_getElem has] using fromWire
    rw [List.take_succ_eq_append_getElem has, List.reverse_append, atRest]
    have next := ih index (appendByte negative value byte) (Nat.le_of_lt inside) idx
    cases negative <;> simpa only [proof_wide_step, appendByte, inverted, bind_ok, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using next

def signedValue (bytes : List U8) (msbFirst : Bool) : Float :=
  let big := (ordered bytes msbFirst).reverse
  let negative := decide (128 ≤ (big.head?.getD 0#u8).val)
  let magnitude := big.foldl (appendByte negative) 0.0
  if negative then -(magnitude + 1.0) else magnitude

private theorem highBit (byte : U8) :
    (byte &&& 128#u8 != 0#u8) = decide (128 ≤ byte.val) := by
  have all : ∀ bits : BitVec 8, (bits &&& 128 != 0) = decide (128 ≤ bits.toNat) := by decide
  exact all byte.bv

theorem wide_correct (data : Slice U8) (width : Usize) (msbFirst : Bool)
    (fits : width.val ≤ data.val.length) (wide : 8 < width.val) :
    integer_to_value_internal data width msbFirst ⦃ out =>
      out.size = width ∧ out.value = some (.LossyNumber (signedValue (data.val.take width.val) msbFirst)) ⦄ := by
  have notZero : width ≠ 0#usize := by intro eq; simp [eq] at wide
  have big : 8#usize < width := wide
  unfold integer_to_value_internal
  simp only [notZero, ↓reduceIte]
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨width⟩ data fits)
  rintro field ⟨wire, size⟩
  change field.val.length = width.val at size
  have bytes : field.val = data.val.take width.val := by simpa [List.slice] using wire
  simp only [big, ↓reduceIte]
  step as ⟨last, lastVal, _⟩
  apply spec_bind (byte_at field last msbFirst (by omega))
  intro high fromWire
  have length : (ordered field.val msbFirst).length = width.val := by
    cases msbFirst <;> simpa [ordered] using size
  have head : (ordered field.val msbFirst).reverse.head?.getD 0#u8 = high := by
    rw [List.head?_reverse, List.getLast?_eq_getElem?, length, ← lastVal, fromWire]
    rfl
  simp only [lift, proof_float_zero, bind_ok]
  apply spec_bind (fold_correct field msbFirst _ width 0.0 (by omega))
  intro magnitude exactFold
  simp only [proof_wide_sign, bind_ok, spec_ok]
  simp only [true_and, Option.some.injEq, DataType.LossyNumber.injEq]
  rw [← bytes]
  simp only [signedValue, head, highBit, exactFold, List.take_of_length_le (Nat.le_of_eq length)]

theorem empty_correct (data : Slice U8) (msbFirst : Bool) :
    integer_to_value_internal data 0#usize msbFirst = ok ⟨some (.Number 0.0), 0#usize⟩ := by
  simp [integer_to_value_internal, proof_float_zero]

#print axioms wide_correct
#print axioms empty_correct
end ProductionWideInteger
