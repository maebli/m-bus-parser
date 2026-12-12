import PackingOnInteger
import ProductionWideIntegerProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

namespace ProductionNarrowInteger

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
  have correct := signedInteger_value (ordered wire msbFirst) (by omega)
  unfold proof_narrow_integer
  apply spec_bind (narrow_packing_correct data width msbFirst fits small)
  rintro ⟨word, shift⟩ ⟨packed, shifted⟩
  change word.bv = littleEndian (ordered wire msbFirst) at packed
  apply spec_bind (U32.sub_spec (x := 64#u32) (y := shift) (by scalar_tac))
  rintro padding ⟨difference, _⟩
  have pad : padding.val = (8 - (ordered wire msbFirst).length) * 8 := by scalar_tac
  apply spec_bind (I64.ShiftLeft_spec word padding (by omega))
  rintro raised ⟨_, left⟩
  apply spec_bind (I64.ShiftRight_spec raised padding (by omega))
  rintro value ⟨_, right⟩
  have signed : value.val = mathematicalValue (ordered wire msbFirst) := by
    change value.bv.toInt = _
    change value.bv = raised.bv.sshiftRight padding.val at right
    change raised.bv = word.bv <<< padding.val at left
    rw [right, left, packed, pad]
    exact correct
  simp only [proof_narrow_float, bind_ok, spec_ok, signed, true_and]
  rfl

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
