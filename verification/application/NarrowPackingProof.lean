import NarrowPacking
import IntegerWireMath

open Aeneas Aeneas.Std Result WP binary_packing_probe
open BinaryField

namespace NarrowPackingProof

def ordered (field : List U8) (msbFirst : Bool) : List U8 :=
  if msbFirst then field.reverse else field

private theorem ordered_length (field : List U8) (msbFirst : Bool) :
    (ordered field msbFirst).length = field.length := by cases msbFirst <;> simp [ordered]

private theorem byte_at (field : Slice U8) (index : Usize) (msbFirst : Bool)
    (inside : index.val < field.val.length) :
    narrow_packing.closure.Insts.CoreOpsFunctionFnTupleUsizeU8.call (msbFirst, field) index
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

private theorem packing_loop (field : Slice U8) (width : Usize) (msbFirst : Bool)
    (size : field.val.length = width.val) (small : width.val ≤ 8) :
    narrow_packing_loop ⟨0#usize, width⟩ msbFirst field 0#i64 0#u32 ⦃ fun (word, shift) =>
      word.bv = littleEndian (ordered field.val msbFirst) ∧ shift.val = 8 * width.val ⦄ := by
  let octets := ordered field.val msbFirst
  have octetSize : octets.length = width.val := (ordered_length _ _).trans size
  unfold narrow_packing_loop
  apply loop.spec_decr_nat (fun (range, _, _) => range.end.val - range.start.val)
    (fun (range, word, shift) =>
      range.end = width ∧ range.start.val ≤ width.val ∧ shift.val = 8 * range.start.val ∧
      word.bv ||| (littleEndian (octets.drop range.start.val) <<< shift.val) = littleEndian octets)
  · rintro ⟨range, word, shift⟩ ⟨endEq, atMost, shifted, packed⟩
    dsimp only at endEq atMost shifted packed ⊢
    have endVal : range.end.val = width.val := congrArg UScalar.val endEq
    by_cases more : range.start.val < range.end.val
    · unfold narrow_packing_loop.body
      apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec range more)
      rintro ⟨item, next⟩ ⟨rfl, advanced, endSame⟩
      have nextEnd : next.end.val = range.end.val := congrArg UScalar.val endSame
      have startInside : range.start.val < field.val.length := by omega
      apply spec_bind (byte_at field range.start msbFirst startInside)
      intro byte found
      simp only [I64.Insts.CoreConvertFromU8.from, bind_ok]
      apply spec_bind (I64.ShiftLeft_spec _ shift (by omega))
      rintro contribution ⟨_, expanded⟩
      simp only [lift, bind_ok]
      apply spec_bind (U32.add_spec (by rw [U32.max_eq]; scalar_tac))
      intro nextShift increased
      have inside : range.start.val < octets.length := by omega
      change octets[range.start.val]? = some byte at found
      have sameByte : octets[range.start.val] = byte := by simpa [getElem?_pos, inside] using found
      rw [List.drop_eq_getElem_cons inside, sameByte] at packed
      change nextShift.val = shift.val + 8 at increased
      apply (spec_ok _).2
      dsimp only
      refine ⟨⟨endSame.trans endEq, by omega, by omega, ?_⟩, by omega⟩
      have count : nextShift.val = 8 + shift.val := by omega
      have expansion : contribution.bv = byte.bv.setWidth 64 <<< shift.val := by
        simpa [UScalar.hcast_bv_eq] using expanded
      simp only [IScalar.bv_or, expansion, advanced, count]
      simpa only [littleEndian, List.foldr_cons, appendOctet, BitVec.shiftLeft_or_distrib,
        ← BitVec.shiftLeft_add, BitVec.or_assoc, BitVec.or_comm] using packed
    · unfold narrow_packing_loop.body
      apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec range (by omega))
      rintro ⟨item, next⟩ ⟨rfl, _⟩
      have empty : octets.drop range.start.val = [] := List.drop_eq_nil_of_le (by omega)
      have exactWord : word.bv = littleEndian octets := by simpa [empty, littleEndian] using packed
      exact (spec_ok _).2 ⟨exactWord, show shift.val = 8 * width.val by omega⟩
  · refine ⟨rfl, by simp, rfl, ?_⟩
    simp

theorem narrow_packing_correct (data : Slice U8) (width : Usize) (msbFirst : Bool)
    (inside : width.val ≤ data.val.length) (small : width.val ≤ 8) :
    narrow_packing data width msbFirst ⦃ fun (word, shift) =>
      word.bv = littleEndian (ordered (data.val.take width.val) msbFirst) ∧ shift.val = 8 * width.val ⦄ := by
  unfold narrow_packing
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨width⟩ data inside)
  rintro field ⟨wire, size⟩
  rw [show data.val.take width.val = field.val by simpa [List.slice] using wire.symm]
  exact packing_loop field width msbFirst size small

theorem narrow_packing_signed_value (data : Slice U8) (width : Usize) (msbFirst : Bool)
    (inside : width.val ≤ data.val.length) (positive : 0 < width.val) (small : width.val ≤ 8) :
    narrow_packing data width msbFirst ⦃ fun (word, shift) =>
      (complementSign word.bv width.val).toInt = mathematicalValue (ordered (data.val.take width.val) msbFirst) ∧
      shift.val = 8 * width.val ⦄ := by
  apply spec_mono (narrow_packing_correct data width msbFirst inside small)
  rintro ⟨word, shift⟩ ⟨packed, shifted⟩
  have size : (data.val.take width.val).length = width.val := by simp [Nat.min_eq_left inside]
  have nonempty : data.val.take width.val ≠ [] := by
    intro empty
    simp [empty] at size
    omega
  have checked := complementSign_wire_order (data.val.take width.val) msbFirst nonempty (by omega)
  rw [size] at checked
  exact ⟨packed.symm ▸ checked, shifted⟩

#print axioms narrow_packing_correct
#print axioms narrow_packing_signed_value

end NarrowPackingProof
