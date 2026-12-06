import Aeneas

open Aeneas Aeneas.Std Result WP

namespace BinaryField

def appendOctet (byte : U8) (word : BitVec 64) : BitVec 64 :=
  (word <<< 8) ||| byte.bv.setWidth 64

def littleEndian (bytes : List U8) : BitVec 64 :=
  bytes.foldr appendOctet 0

def signedInteger (bytes : List U8) : Int :=
  let padding := (8 - bytes.length) * 8
  (((littleEndian bytes) <<< padding).sshiftRight padding).toInt

private theorem shiftedSignExtension (word : BitVec 64) (width : Nat)
    (positive : 0 < width) (fits : width ≤ 64) :
    (word <<< (64 - width)).sshiftRight (64 - width) = (word.setWidth width).signExtend 64 := by
  ext index inside
  simp only [← BitVec.getLsbD_eq_getElem inside, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_signExtend, inside, decide_true, Bool.true_and, show ¬64 ≤ index by omega,
    decide_false, Bool.not_false]
  by_cases beforeSign : index < width
  · simp [beforeSign, show 64 - width + index < 64 by omega, show ¬64 - width + index < 64 - width by omega,
      show 64 - width + index - (64 - width) = index by omega]
    exact (BitVec.getLsbD_eq_getElem inside).symm
  · simp [beforeSign, show ¬64 - width + index < 64 by omega, BitVec.msb_eq_getLsbD_last,
      show width - 1 < width by omega, show ¬63 < 64 - width by omega, show 63 - (64 - width) = width - 1 by omega]
    exact (BitVec.getLsbD_eq_getElem (by omega : width - 1 < 64)).symm

theorem signedInteger_twosComplement (bytes : List U8) (nonempty : bytes ≠ []) (fits : bytes.length ≤ 8) :
    signedInteger bytes = ((littleEndian bytes).setWidth (8 * bytes.length)).toInt := by
  have positive : 0 < bytes.length := List.length_pos_iff.mpr nonempty
  have padding : (8 - bytes.length) * 8 = 64 - 8 * bytes.length := by omega
  simp only [signedInteger, padding]
  rw [shiftedSignExtension _ _ (by omega) (by omega), BitVec.toInt_signExtend_of_le (by omega)]

def magnitude : List U8 → Nat
  | [] => 0
  | byte :: rest => byte.val + 256 * magnitude rest

theorem littleEndian_magnitude (bytes : List U8) (fits : bytes.length ≤ 8) :
    (littleEndian bytes).toNat = magnitude bytes ∧ magnitude bytes < 2 ^ (8 * bytes.length) := by
  induction bytes with
  | nil => decide
  | cons byte rest ih =>
    have tailFits : rest.length ≤ 8 := by simp at fits; omega
    obtain ⟨tail, bound⟩ := ih tailFits
    have octet : byte.val < 256 := by scalar_tac
    have radix : 2 ^ (8 * (byte :: rest).length) = 2 ^ (8 * rest.length) * 256 := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add]
    have valueBound : magnitude (byte :: rest) < 2 ^ (8 * (byte :: rest).length) := by
      rw [magnitude, radix]
      omega
    have withinWord : 2 ^ (8 * (byte :: rest).length) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have shifted : (littleEndian rest).toNat <<< 8 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq, tail]
      dsimp [magnitude] at valueBound ⊢
      omega
    have narrow : (byte.bv.setWidth 64).toNat = byte.val := by
      simp only [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, valueBound⟩
    change ((littleEndian rest <<< 8) ||| byte.bv.setWidth 64).toNat = magnitude (byte :: rest)
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt shifted, narrow,
      ← Nat.shiftLeft_add_eq_or_of_lt octet, Nat.shiftLeft_eq, tail, magnitude]
    omega

def mathematicalValue (bytes : List U8) : Int :=
  if 2 * magnitude bytes < 2 ^ (8 * bytes.length) then (magnitude bytes : Int)
  else (magnitude bytes : Int) - ((2 ^ (8 * bytes.length) : Nat) : Int)

theorem signedInteger_value (bytes : List U8) (fits : bytes.length ≤ 8) :
    signedInteger bytes = mathematicalValue bytes := by
  by_cases empty : bytes = []
  · subst bytes
    decide
  · obtain ⟨unsigned, bound⟩ := littleEndian_magnitude bytes fits
    rw [mathematicalValue, signedInteger_twosComplement bytes empty fits, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_setWidth, unsigned, Nat.mod_eq_of_lt bound]

def complementSign (word : BitVec 64) (bytes : Nat) : BitVec 64 :=
  let bits := 8 * bytes
  if bytes < 8 ∧ word.getLsbD (bits - 1) = true then
    -((word ^^^ ((1#64 <<< bits) - 1)) + 1)
  else word

private theorem complementSign_extend (word : BitVec 64) (bytes : Nat)
    (positive : 0 < bytes) (fits : bytes ≤ 8)
    (narrow : ((word.setWidth (8 * bytes)).setWidth 64) = word) :
    complementSign word bytes = (word.setWidth (8 * bytes)).signExtend 64 := by
  by_cases small : bytes < 8
  · have bitPositive : 0 < 8 * bytes := by omega
    have bitFits : 8 * bytes < 64 := by omega
    by_cases sign : word.getLsbD (8 * bytes - 1) = true
    · have mask : (1#64 <<< (8 * bytes)) - 1 =
          (BitVec.allOnes (8 * bytes)).setWidth 64 := by
        have power : 1 ≤ BitVec.twoPow 64 (8 * bytes) := by
          rw [BitVec.le_def, BitVec.toNat_twoPow_of_lt bitFits]
          exact Nat.one_le_two_pow
        apply BitVec.eq_of_toNat_eq
        rw [← BitVec.twoPow_eq, BitVec.toNat_sub_of_le power, BitVec.toNat_twoPow_of_lt bitFits,
          BitVec.toNat_setWidth, BitVec.toNat_allOnes]
        exact (Nat.mod_eq_of_lt (by
          have := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) bitFits
          omega)).symm
      have masked : (~~~word.setWidth (8 * bytes)).setWidth 64 =
          word ^^^ (BitVec.allOnes (8 * bytes)).setWidth 64 := by
        rw [← BitVec.xor_allOnes, BitVec.setWidth_xor, narrow]
      simp only [complementSign, small, sign, and_self, ite_true, mask, BitVec.neg_add]
      rw [BitVec.signExtend_eq_not_setWidth_not_of_msb_true (by
        simp [BitVec.msb_setWidth, bitPositive, sign]), masked]
      exact (BitVec.not_eq_neg_add _).symm
    · have msb : (word.setWidth (8 * bytes)).msb = false := by
        simp [BitVec.msb_setWidth, sign]
      simp [complementSign, sign, BitVec.signExtend_eq_setWidth_of_msb_false msb, narrow]
  · have exactWidth : bytes = 8 := by omega
    subst bytes
    simp [complementSign]

theorem complementSign_value (bytes : List U8) (nonempty : bytes ≠ []) (fits : bytes.length ≤ 8) :
    (complementSign (littleEndian bytes) bytes.length).toInt = mathematicalValue bytes := by
  have positive := List.length_pos_iff.mpr nonempty
  obtain ⟨unsigned, bound⟩ := littleEndian_magnitude bytes fits
  have narrow : (((littleEndian bytes).setWidth (8 * bytes.length)).setWidth 64) = littleEndian bytes := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, unsigned, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega : 8 * bytes.length ≤ 64)))]
  rw [complementSign_extend _ _ positive fits narrow, ← shiftedSignExtension _ _ (by omega) (by omega)]
  rw [← signedInteger_value bytes fits]
  simp only [signedInteger, show (8 - bytes.length) * 8 = 64 - 8 * bytes.length by omega]

theorem complementSign_wire_order (wire : List U8) (msbFirst : Bool)
    (nonempty : wire ≠ []) (fits : wire.length ≤ 8) :
    let little := if msbFirst then wire.reverse else wire
    (complementSign (littleEndian little) wire.length).toInt = mathematicalValue little := by
  cases msbFirst
  · exact complementSign_value wire nonempty fits
  · simpa using complementSign_value wire.reverse (by simpa using nonempty) (by simpa using fits)

#print axioms complementSign_wire_order

theorem magnitude_all_ones (bytes : List U8) (fits : bytes.length ≤ 8) :
    magnitude bytes + 1 = 2 ^ (8 * bytes.length) ↔ ∀ byte ∈ bytes, byte.val = 255 := by
  induction bytes with
  | nil => simp [magnitude]
  | cons byte tail ih =>
    have shorter : tail.length ≤ 8 := by simp at fits; omega
    have bound := (littleEndian_magnitude tail shorter).2
    have octet : byte.val < 256 := by scalar_tac
    have radix : 2 ^ (8 * (byte :: tail).length) = 2 ^ (8 * tail.length) * 256 := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add]
    rw [radix, magnitude, List.forall_mem_cons, ← ih shorter]
    omega

theorem unsigned_mask (width : Nat) (nonempty : 0 < width) (fits : width ≤ 8) :
    ((BitVec.allOnes 64) >>> (64 - width * 8)).toNat + 1 = 2 ^ (8 * width) := by
  have cases : width = 1 ∨ width = 2 ∨ width = 3 ∨ width = 4 ∨ width = 5 ∨ width = 6 ∨ width = 7 ∨ width = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem unsigned_wire (bytes : List U8) (msbFirst : Bool)
    (nonempty : 0 < bytes.length) (fits : bytes.length ≤ 8) :
    let little := if msbFirst then bytes.reverse else bytes
    let scanned := (if msbFirst then bytes else bytes.reverse).foldl
      (fun word byte => appendOctet byte word) 0
    scanned.toNat = magnitude little ∧
      (scanned = (BitVec.allOnes 64) >>> (64 - bytes.length * 8) ↔
        ∀ byte ∈ bytes, byte.val = 255) := by
  have aligned : (if msbFirst then bytes else bytes.reverse).foldl
      (fun word byte => appendOctet byte word) 0 =
      littleEndian (if msbFirst then bytes.reverse else bytes) := by
    cases msbFirst <;> simp [littleEndian, List.foldr_reverse, List.foldl_reverse]
  dsimp only
  rw [aligned]
  have width : (if msbFirst then bytes.reverse else bytes).length = bytes.length := by
    cases msbFirst <;> simp
  have value := (littleEndian_magnitude (if msbFirst then bytes.reverse else bytes) (width ▸ fits)).1
  have sentinel := magnitude_all_ones (if msbFirst then bytes.reverse else bytes) (width ▸ fits)
  have mask := unsigned_mask bytes.length nonempty fits
  refine ⟨value, ?_⟩
  rw [← BitVec.toNat_inj, value]
  rw [width, ← mask, Nat.add_right_cancel_iff] at sentinel
  cases msbFirst <;> simpa using sentinel

#print axioms unsigned_wire

end BinaryField
