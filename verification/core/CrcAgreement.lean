import CompactSignatureProof
import WirelessCrcProof

open Aeneas Aeneas.Std Result WP CrcPolynomial

namespace CrcAgreement

private theorem bitXor (a b : BitVec 16) : polynomialBit (a ^^^ b) = polynomialBit a ^^^ polynomialBit b := by
  cases left : a.msb <;> cases right : b.msb <;>
    simp [polynomialBit, BitVec.msb_xor, left, right, BitVec.shiftLeft_xor_distrib] <;> try ac_rfl
  rw [show (a <<< 1 ^^^ 15717#16) ^^^ (b <<< 1 ^^^ 15717#16) =
      (a <<< 1 ^^^ b <<< 1) ^^^ (15717#16 ^^^ 15717#16) by ac_rfl]
  simp

private theorem iterateXor (n : Nat) (a b : BitVec 16) :
    polynomialBit^[n] (a ^^^ b) = polynomialBit^[n] a ^^^ polynomialBit^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, bitXor, ih]

private theorem byteShift : ∀ value : BitVec 8,
    polynomialByte (value.setWidth 16) = value.setWidth 16 <<< 8 := by decide

private theorem decompose (state : BitVec 16) :
    state = ((state >>> 8) <<< 8) ^^^ (state.setWidth 8).setWidth 16 := by
  ext i hi
  by_cases low : i < 8 <;> simp [low, BitVec.getElem_setWidth, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft]
  · exact (BitVec.getLsbD_eq_getElem hi).symm
  · rw [show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem topShift (state : BitVec 16) :
    (state.setWidth 8).setWidth 16 <<< 8 = state <<< 8 := by
  ext i hi
  by_cases low : i < 8 <;> simp [low, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]
  simp [show i - 8 < 8 by omega, BitVec.getLsbD_eq_getElem (show i - 8 < 16 by omega)]

private theorem disjoint (state : BitVec 16) (byte : BitVec 8) :
    ((state <<< 8) ||| byte.setWidth 16) = (state <<< 8) ^^^ byte.setWidth 16 := by
  ext i hi
  by_cases low : i < 8 <;> simp [low, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]

  simp [BitVec.getLsbD_of_ge byte i (by omega)]

private theorem byteXor (a b : BitVec 16) :
    polynomialByte (a ^^^ b) = polynomialByte a ^^^ polynomialByte b := iterateXor 8 a b

private theorem append_one (state : BitVec 16) (byte : U8) :
    WirelessCrc.appendByte state byte = polynomialByte state ^^^ byte.bv.setWidth 16 := by
  have process := congrArg polynomialByte (decompose state)
  rw [byteXor, byteShift, topShift] at process
  unfold WirelessCrc.appendByte
  rw [disjoint, process]
  ac_rfl

private def normalize (state : BitVec 16) := polynomialByte (polynomialByte state)

private theorem step_agrees (state : BitVec 16) (byte : U8) :
    normalize (WirelessCrc.appendByte state byte) = CompactSignature.updateByte (normalize state) byte := by
  simp only [normalize, append_one, CompactSignature.updateByte, byteXor, byteShift]

private theorem fold_agrees (wire : List U8) (state : BitVec 16) :
    normalize (wire.foldl WirelessCrc.appendByte state) =
      wire.foldl CompactSignature.updateByte (normalize state) := by
  induction wire generalizing state with
  | nil => rfl
  | cons byte rest ih => simp only [List.foldl_cons, ih, step_agrees]

theorem checksums_agree (wire : List U8) : WirelessCrc.checksum wire = CompactSignature.signature wire := by
  change (WirelessCrc.appendByte (WirelessCrc.appendByte (wire.foldl WirelessCrc.appendByte 0) 0#u8) 0#u8) ^^^
    BitVec.allOnes 16 = ~~~(wire.foldl CompactSignature.updateByte 0)
  have finalZero (s : BitVec 16) : WirelessCrc.appendByte s 0#u8 = polynomialByte s := by simp [append_one]
  rw [finalZero, finalZero, BitVec.xor_allOnes]
  have initial : normalize 0 = 0 := by decide
  have result := fold_agrees wire 0
  rw [initial] at result
  exact congrArg (fun bits : BitVec 16 => ~~~bits) result

theorem implementations_agree (data : Slice U8) : wireless_mbus_link_layer.crc16_en13757 data
    ⦃ wireless => m_bus_application_layer.compact.format_signature data ⦃ compact => compact = wireless ⦄ ⦄ := by
  apply spec_mono (WirelessCrc.crc_correct data)
  intro wireless linkValue
  apply spec_mono (CompactSignature.signature_correct data)
  intro compact formatValue
  apply U16.bv_eq_imp_eq
  exact formatValue.trans ((checksums_agree _).symm.trans linkValue.symm)

#print axioms implementations_agree

end CrcAgreement
