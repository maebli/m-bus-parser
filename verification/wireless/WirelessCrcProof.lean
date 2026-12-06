import FormatA
import CrcPolynomial

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace WirelessCrc

export CrcPolynomial (polynomialBit polynomialByte)
open CrcPolynomial (signedRange)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem table_matches_polynomial : ∀ index : Fin 256,
    (crc16.EN_13757_TABLE.val[index.val]!).bv =
      polynomialByte ((BitVec.ofNat 16 index.val) <<< 8) := by
  unfold crc16.EN_13757_TABLE
  decide

open crc16.EN_13757.Insts.Crc16CrcType

def appendByte (state : BitVec 16) (byte : U8) : BitVec 16 :=
  ((state <<< 8) ||| byte.bv.setWidth 16) ^^^ polynomialByte ((state >>> 8) <<< 8)

private theorem lookupPolynomial (high : U16) (highBound : high.val < 256) :
    crc16.EN_13757_TABLE.index_usize (UScalar.cast .Usize (high &&& 255#u16))
      ⦃ value => value.bv = polynomialByte (high.bv <<< 8) ⦄ := by
  have mask : high.val &&& 255 = high.val := by
    rw [show high.val &&& 255 = high.val % 256 from Nat.and_two_pow_sub_one_eq_mod _ 8]
    exact Nat.mod_eq_of_lt highBound
  have indexVal : (UScalar.cast .Usize (high &&& 255#u16)).val = high.val := by
    simp [UScalar.cast_val_eq, mask]
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  step
  have entry := table_matches_polynomial ⟨high.val, highBound⟩
  have entryBound : high.val < crc16.EN_13757_TABLE.val.length := by simpa using highBound
  rw [getElem!_pos crc16.EN_13757_TABLE.val high.val entryBound] at entry
  change (crc16.EN_13757_TABLE.val[high.val]).bv = polynomialByte (BitVec.ofNat 16 high.val <<< 8) at entry
  simp only [U16.BitVec_ofNat_val] at entry
  simp [*]

private theorem updateStep (data : Slice U8) (range : core.ops.range.Range Usize) (state : U16)
    (more : range.start.val < range.end.val) (limit : range.end.val ≤ data.val.length) :
    update_loop.body data range state ⦃ result => ∃ next value,
      result = ControlFlow.cont (next, value) ∧ next.start.val = range.start.val + 1 ∧
      next.end = range.end ∧ value.bv = appendByte state.bv (data.val[range.start.val]'(by omega)) ⦄ := by
  unfold update_loop.body
  step
  simp [more] at *
  rw [o_post.1]
  step
  step
  simp [lift]
  step
  have highBound : i5.val < 256 := by
    have stateBound : state.val < 65536 := by scalar_tac
    simpa [i5_post, Nat.shiftRight_eq_div_pow] using (show state.val / 256 < 256 by omega)
  apply spec_bind (lookupPolynomial i5 highBound)
  intro entry found
  simp [spec_ok, appendByte, found, i2_post, result_post1, i5_post1, o_post.2, o_post1]

theorem update_correct (data : Slice U8) (state : U16) :
    update state data ⦃ result => result.bv = data.val.foldl appendByte state.bv ⦄ := by
  unfold update update_loop
  apply loop.spec_decr_nat
    (fun (range, _) => data.val.length - range.start.val)
    (fun (range, value) => range.end.val = data.val.length ∧
      (data.val.drop range.start.val).foldl appendByte value.bv = data.val.foldl appendByte state.bv)
  · rintro ⟨range, value⟩ ⟨limit, invariant⟩
    dsimp only at limit invariant ⊢
    by_cases more : range.start.val < range.end.val
    · apply spec_mono (updateStep data range value more limit.le)
      rintro _ ⟨next, newValue, rfl, advanced, endEq, valueEq⟩
      have inside : range.start.val < data.val.length := by omega
      rw [List.drop_eq_getElem_cons inside] at invariant
      simp only [List.foldl_cons] at invariant
      exact ⟨⟨endEq ▸ limit, by simpa only [advanced, valueEq] using invariant⟩, by simp [advanced]; omega⟩
    · unfold update_loop.body
      apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec range (by omega))
      have ended : data.val.length ≤ range.start.val := by omega
      rintro ⟨_, next⟩ ⟨rfl, same⟩
      simpa [spec_ok, List.drop_eq_nil_of_le ended] using invariant
  · simp

private theorem init_correct : crc16.EN_13757.Insts.Crc16CrcType.init ⦃ value => value = 0#u16 ⦄ := by
  unfold crc16.EN_13757.Insts.Crc16CrcType.init init_loop
  apply loop.spec_decr_nat
    (fun (range, _) => (range.end.val - range.start.val).toNat)
    (fun (_, value) => value = 0#u16)
  · rintro ⟨range, value⟩ rfl
    unfold init_loop.body
    apply spec_bind (signedRange range)
    rintro ⟨which, next⟩ ⟨outcome, last⟩
    by_cases more : range.start.val < range.end.val
    · simp [more] at outcome
      rw [outcome.1]
      simp [lift]
      step
      refine ⟨UScalar.eq_of_val_eq (by simpa using crc3_post), ?_, more⟩
      rw [last, outcome.2]
      omega
    · simp [more] at outcome
      rw [outcome.1]
      simp [spec_ok]
  · rfl

private def zeroByte (state : BitVec 16) := appendByte state 0#u8

private theorem finish_correct (initial : U16) :
    get_loop ⟨0#i32, 2#i32⟩ initial ⦃ result => result.bv = zeroByte (zeroByte initial.bv) ⦄ := by
  unfold get_loop
  apply loop.spec_decr_nat
    (fun (range, _) => (range.end.val - range.start.val).toNat)
    (fun (range, value) => zeroByte^[(range.end.val - range.start.val).toNat] value.bv =
      zeroByte (zeroByte initial.bv))
  · rintro ⟨range, value⟩ invariant
    dsimp only at invariant ⊢
    unfold get_loop.body
    apply spec_bind (signedRange range)
    rintro ⟨which, next⟩ ⟨outcome, last⟩
    by_cases more : range.start.val < range.end.val
    · simp [more] at outcome
      rw [outcome.1]
      step
      step
      simp [lift]
      have bound : i1.val < 256 := by
        have : value.val < 65536 := by scalar_tac
        simp [Nat.shiftRight_eq_div_pow] at i1_post
        omega
      apply spec_bind (lookupPolynomial i1 bound)
      intro entry found
      have remaining : (range.end.val - range.start.val).toNat =
          (next.end.val - next.start.val).toNat + 1 := by rw [last, outcome.2]; omega
      rw [remaining, Function.iterate_succ_apply] at invariant
      apply (spec_ok _).2
      refine ⟨?_, by rw [last, outcome.2]; omega, more⟩
      simpa [zeroByte, appendByte, found, i1_post1, r_post1] using invariant
    · simp [more] at outcome
      rw [outcome.1]
      have ended : (range.end.val - range.start.val).toNat = 0 := by omega
      simpa [spec_ok, ended] using invariant
  · rfl

def checksum (bytes : List U8) : BitVec 16 :=
  let remainder := bytes.foldl appendByte 0
  zeroByte (zeroByte remainder) ^^^ 0xFFFF

theorem crc_correct (data : Slice U8) :
    crc16_en13757 data ⦃ value => value.bv = checksum data.val ⦄ := by
  unfold crc16_en13757 crc16.State.calculate
  apply spec_bind init_correct
  rintro _ rfl
  apply spec_bind (update_correct data _)
  intro state updated
  change crc16.EN_13757.Insts.Crc16CrcType.get state ⦃ _ ⦄
  unfold crc16.EN_13757.Insts.Crc16CrcType.get
  apply spec_bind (finish_correct state)
  intro final finished
  simp [spec_ok, checksum, finished, updated]

#print axioms table_matches_polynomial
#print axioms update_correct
#print axioms crc_correct

end WirelessCrc
