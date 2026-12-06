import PackingOnInteger
import ProductionWideIntegerProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

namespace ProductionNarrowInteger

private theorem checkedInt (n : Int) (range : IScalar.inBounds .I64 n) :
    IScalar.tryMk .I64 n ⦃ out => out.val = n ⦄ := by
  have model := IScalar.tryMkOpt_eq .I64 n
  cases h : IScalar.tryMkOpt .I64 n with
  | none =>
    simp only [h] at model
    exact False.elim (model range)
  | some out =>
    simp only [h] at model
    simpa only [IScalar.tryMk, h, Result.ofOption, spec_ok] using model.1

set_option maxRecDepth 8192 in
private theorem power_two (shift : U32) (bound : shift.val ≤ 56) :
    core.num.I64.pow 2#i64 shift ⦃ out =>
      out.val = Int.ofNat (2 ^ shift.val) ∧ out.bv = (1#64 <<< shift.val) ⦄ := by
  have limit : 2 ^ shift.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) bound
  let power := (2 : Int) ^ shift.val
  have positive : 0 ≤ power := by positivity
  have upper : power ≤ 2 ^ 56 := by dsimp [power]; exact_mod_cast limit
  have inRange : IScalar.inBounds .I64 power := by
    change -(2 ^ (64 - 1) : Int) ≤ power ∧ power < 2 ^ (64 - 1)
    constructor <;> omega
  unfold core.num.I64.pow
  rw [show (2#i64).val = 2 by scalar_tac]
  apply spec_mono (checkedInt power inRange)
  intro out value
  constructor
  · simpa [power] using value
  · apply BitVec.eq_of_toInt_eq
    change out.val = (BitVec.twoPow 64 shift.val).toInt
    simp only [BitVec.toInt_twoPow, show ¬ 64 ≤ shift.val by omega, show shift.val + 1 ≠ 64 by omega, ↓reduceIte]
    exact value

private theorem signBit (word : BitVec 64) (i : Nat) (bound : i < 64) :
    (word.sshiftRight i &&& 1#64 = 1#64) ↔ word.getLsbD i = true := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  simp only [BitVec.getLsbD_sshiftRight, Nat.add_zero, bound, ↓reduceIte]
  cases word.getLsbD i <;> decide

private theorem correction (word : I64) (shift : U32) (small : shift.val ≤ 56)
    (fits : word.bv.toNat < 2 ^ shift.val) :
    (do
      let power ← core.num.I64.pow 2#i64 shift
      let mask ← power - 1#i64
      let raised ← (word ^^^ mask) + 1#i64
      -.raised) ⦃ out => I64.bv out = -((I64.bv word ^^^ ((1#64 <<< shift.val) - (1 : BitVec 64))) + (1 : BitVec 64)) ⦄ := by
  have oneValue : (1#i64).val = 1 := by scalar_tac
  have limit : 2 ^ shift.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) small
  have bitLimit : shift.val < 64 := by omega
  apply spec_bind (power_two shift small)
  rintro power ⟨integer, bits⟩
  have integerPositive : 0 ≤ power.val := by rw [integer]; exact Int.natCast_nonneg _
  have powerPos := Nat.one_le_two_pow (n := shift.val)
  apply spec_bind (I64.sub_bv_spec (x := power) (y := 1#i64)
    (by rw [I64.min_eq, oneValue]; omega)
    (by rw [I64.max_eq]; scalar_tac))
  rintro mask ⟨_, maskBits⟩
  have maskNat : mask.bv.toNat < 2 ^ shift.val := by
    rw [maskBits, bits]
    change ((BitVec.twoPow 64 shift.val) - 1#64).toNat < _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_twoPow_of_lt bitLimit]; exact powerPos),
      BitVec.toNat_twoPow_of_lt bitLimit]
    change 2 ^ shift.val - 1 < _
    omega
  have xorNat : (word ^^^ mask).bv.toNat < 2 ^ shift.val := by
    exact Nat.xor_lt_two_pow fits maskNat
  have xorVal : (word ^^^ mask).val = ((word ^^^ mask).bv.toNat : Int) := by
    change (word ^^^ mask).bv.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · rename_i outside
      change ¬ 2 * (word ^^^ mask).bv.toNat < 2 ^ 64 at outside
      omega
  apply spec_bind (I64.add_bv_spec (x := word ^^^ mask) (y := 1#i64)
    (by rw [I64.min_eq]; scalar_tac)
    (by rw [I64.max_eq]; scalar_tac))
  rintro raised ⟨sumValue, sumBits⟩
  have sumPositive : 0 < raised.val := by
    change raised.val = (word ^^^ mask).val + 1 at sumValue
    omega
  apply spec_mono (IScalar.neg_step raised (by rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]; omega))
  intro out negated
  have signed := congrArg (BitVec.ofInt 64) negated
  change BitVec.ofInt 64 out.bv.toInt = BitVec.ofInt 64 (-raised.bv.toInt) at signed
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at signed
  change I64.bv out = -(I64.bv raised) at signed
  change I64.bv raised = (I64.bv word ^^^ I64.bv mask) + 1 at sumBits
  change I64.bv mask = I64.bv power - 1 at maskBits
  change I64.bv power = 1#64 <<< shift.val at bits
  rw [signed, sumBits, maskBits, bits]

open BinaryField NarrowPackingProof

theorem narrow_correct (data : Slice U8) (width : Usize) (msbFirst : Bool)
    (fits : width.val ≤ data.val.length) (positive : 0 < width.val) (small : width.val ≤ 8) :
    proof_narrow_integer data width msbFirst ⦃ out =>
      out.size = width ∧ out.value = some (.Number
        (mathematicalValue (ordered (data.val.take width.val) msbFirst)).toInt64.toFloat) ⦄ := by
  let wire := data.val.take width.val
  have length : wire.length = width.val := by simp [wire, Nat.min_eq_left fits]
  have orderedLength : (ordered wire msbFirst).length = width.val := by
    cases msbFirst <;> simpa [ordered] using length
  have nonempty : wire ≠ [] := by intro empty; rw [empty] at length; simp at length; omega
  have correct := complementSign_wire_order wire msbFirst nonempty (by omega)
  change (complementSign (littleEndian (ordered wire msbFirst)) wire.length).toInt =
    mathematicalValue (ordered wire msbFirst) at correct
  rw [length] at correct
  unfold proof_narrow_integer
  apply spec_bind (narrow_packing_correct data width msbFirst fits small)
  rintro ⟨word, shift⟩ ⟨packed, shifted⟩
  change word.bv = littleEndian (ordered wire msbFirst) at packed
  rw [← packed] at correct
  apply spec_bind (U32.sub_spec (x := shift) (y := 1#u32) (by scalar_tac))
  rintro index ⟨subtracted, _⟩
  change index.val = shift.val - 1 at subtracted
  apply spec_bind (I64.ShiftRight_spec word index (by omega))
  rintro shiftedWord ⟨_, shiftedBits⟩
  simp only [lift, bind_ok]
  change I64.bv shiftedWord = (I64.bv word).sshiftRight index.val at shiftedBits
  have sign : (shiftedWord &&& 1#i64 = 1#i64) ↔ word.bv.getLsbD (8 * width.val - 1) = true := by
    constructor
    · intro eq
      have bits := congrArg IScalar.bv eq
      change I64.bv shiftedWord &&& 1#64 = 1#64 at bits
      rw [shiftedBits, (signBit _ _ (by omega)), subtracted, shifted] at bits
      exact bits
    · intro bit
      apply (IScalar.eq_equiv_bv_eq _ _).mpr
      change I64.bv shiftedWord &&& 1#64 = 1#64
      rw [shiftedBits, (signBit _ _ (by omega)), subtracted, shifted]
      exact bit
  have finish (finalWord : I64) (finalBits : finalWord.bv = complementSign word.bv width.val) :
      (do
        let value ← proof_narrow_float finalWord
        ok (Data.mk (some (.Number value)) width)) ⦃ out =>
          out.size = width ∧ out.value = some (.Number (mathematicalValue (ordered wire msbFirst)).toInt64.toFloat) ⦄ := by
    have finalValue : finalWord.val = mathematicalValue (ordered wire msbFirst) :=
      (congrArg BitVec.toInt finalBits).trans correct
    simp only [proof_narrow_float, bind_ok, spec_ok, finalValue, true_and]
  by_cases short : width < 8#usize
  · have narrow : width.val < 8 := short
    simp only [short, ↓reduceIte]
    by_cases negative : shiftedWord &&& 1#i64 = 1#i64
    · simp only [negative, ↓reduceIte]
      obtain ⟨value, bound⟩ := littleEndian_magnitude (ordered wire msbFirst) (by omega)
      have magnitudeBound : word.bv.toNat < 2 ^ shift.val := by
        rw [packed, value, shifted]
        rwa [orderedLength] at bound
      apply spec_bind (correction word shift (by omega) magnitudeBound)
      intro finalWord bits
      apply finish
      simpa only [complementSign, narrow, sign.mp negative, and_self, ↓reduceIte, shifted] using bits
    · simp only [negative, ↓reduceIte, bind_ok]
      exact finish word (by simp [complementSign, mt sign.mpr negative])
  · simp only [short, ↓reduceIte, bind_ok]
    have full : ¬ width.val < 8 := short
    exact finish word (by simp [complementSign, full])

def integerValue (field : List U8) (msbFirst : Bool) : DataType :=
  if field.length = 0 then .Number 0.0
  else if field.length ≤ 8 then .Number (mathematicalValue (ordered field msbFirst)).toInt64.toFloat
  else .LossyNumber (ProductionWideInteger.signedValue field msbFirst)

theorem integer_correct (data : Slice U8) (width : Usize) (msbFirst : Bool)
    (fits : width.val ≤ data.val.length) :
    integer_to_value_internal data width msbFirst ⦃ out =>
      out.size = width ∧ out.value = some (integerValue (data.val.take width.val) msbFirst) ⦄ := by
  have size : (data.val.take width.val).length = width.val := by simp [Nat.min_eq_left fits]
  by_cases zero : width = 0#usize
  · subst width
    rw [ProductionWideInteger.empty_correct, spec_ok]
    exact ⟨rfl, rfl⟩
  · by_cases small : width.val ≤ 8
    · have positive : 0 < width.val := by scalar_tac
      have atMost : ¬ (8#usize < width) := by exact Nat.not_lt.mpr small
      unfold integer_to_value_internal
      simp only [zero, ↓reduceIte]
      apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨width⟩ data fits)
      rintro field _
      simp only [atMost, ↓reduceIte, integerValue, size, Nat.ne_of_gt positive, small]
      exact narrow_correct data width msbFirst fits positive small
    · have nonempty : width.val ≠ 0 := by omega
      simpa only [integerValue, size, nonempty, small, ↓reduceIte] using
        ProductionWideInteger.wide_correct data width msbFirst fits (by omega)

#print axioms narrow_correct
#print axioms integer_correct

end ProductionNarrowInteger
