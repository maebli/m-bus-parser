import Aeneas
import Std.Tactic.BVDecide

open Aeneas Aeneas.Std

namespace ProductionFloatRecord

def wireBits (order : Bool) (a b c d : U8) : UInt32 :=
  .ofBitVec (if order then a.bv ++ b.bv ++ c.bv ++ d.bv else d.bv ++ c.bv ++ b.bv ++ a.bv)

def widened (order : Bool) (a b c d : U8) : Float :=
  (Float32.ofBits (wireBits order a b c d)).toFloat

private theorem little_concat (a b c d : BitVec 8) :
    BitVec.fromLEBytes [a, b, c, d] = d ++ c ++ b ++ a := by
  simp only [BitVec.fromLEBytes.eq_1, BitVec.fromLEBytes.eq_2, List.length_cons, List.length_nil,
    BitVec.append_def, BitVec.shiftLeftZeroExtend_eq, BitVec.setWidth'_eq, BitVec.setWidth_zero,
    BitVec.zero_shiftLeft, BitVec.setWidth_eq, BitVec.or_comm]
  simp only [BitVec.zero_or]

theorem bit_cast (order : Bool) (a b c d : U8) :
    let bytes := Array.make 4#usize [a, b, c, d]
    let word := if order then Aeneas.Std.core.num.U32.from_be_bytes bytes
      else Aeneas.Std.core.num.U32.from_le_bytes bytes
    word.val.toUInt32 = wireBits order a b c d := by
  cases order
  · change UInt32.ofNat (UInt32.ofBitVec (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv])).toNat = _
    rw [UInt32.ofNat_toNat, little_concat]
    rfl
  · change UInt32.ofNat (UInt32.ofBitVec (BitVec.fromLEBytes [d.bv, c.bv, b.bv, a.bv])).toNat = _
    rw [UInt32.ofNat_toNat, little_concat]
    rfl

def nanEncoding (bits : UInt32) : Prop :=
  bits.toBitVec.extractLsb' 23 8 = 255#8 ∧ bits.toBitVec.extractLsb' 0 23 ≠ 0#23

theorem nan_input (bits : UInt32) (encoded : nanEncoding bits) :
    Float32.ofBits bits = Float32.nan := by
  obtain ⟨exponent, fraction⟩ := encoded
  have unpacked : Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 bits.toBitVec = .notANumber := by
    unfold Float.Model.UnpackedFloat.unpack
    change (if bits.toBitVec.extractLsb' 23 8 = 255#8 then _ else _) = _
    simp only [exponent, ite_true]
    change (if bits.toBitVec.extractLsb' 0 23 = 0#23 then _ else Float.Model.UnpackedFloat.notANumber) = _
    rw [ite_eq_right fraction]
  rw [Float32.ofBits, Float32.Model.ofBits, unpacked]
  rfl

def components (bits : UInt32) : Float.Model.UnpackedFloat :=
  let fraction := bits.toBitVec.extractLsb' 0 23
  let exponent := bits.toBitVec.extractLsb' 23 8
  let sign := Float.Model.UnpackedFloat.Sign.ofBitVec (bits.toBitVec.extractLsb' 31 1)
  if exponent = 255#8 then
    if fraction = 0#23 then .infinity sign else .notANumber
  else if exponent = 0#8 then
    if zero : fraction = 0#23 then .zero sign
    else .finite sign fraction.toNat (-149) (by
      simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero] using zero)
  else .finite sign (2 ^ 23 + fraction.toNat) (Int.ofNat exponent.toNat - 150) (by omega)

theorem components_exact (bits : UInt32) :
    Float32.ofBits bits = Float32.ofModel (Float32.Model.pack (components bits)) := by
  unfold Float32.ofBits Float32.Model.ofBits
  apply congrArg (fun value => Float32.ofModel (Float32.Model.pack value))
  unfold Float.Model.UnpackedFloat.unpack components
  change (if bits.toBitVec.extractLsb' 23 8 = 255#8 then _ else _) = _
  split <;> rename_i full
  · by_cases zero : bits.toBitVec.extractLsb' 0 23 = 0#23 <;>
      simp [full, zero, Float.Model.UnpackedFloat.unpackSign, Float.Model.UnpackedFloat.unpackMantissa]
  · simp only [full, ite_false, Float.Model.UnpackedFloat.unpackExponent]
    change (if bits.toBitVec.extractLsb' 23 8 = 0#8 then _ else _) = _
    split <;> rename_i zero
    · simp [zero, Float.Model.UnpackedFloat.unpackSign, Float.Model.UnpackedFloat.unpackMantissa,
        Float.Model.Format.exponentBias, Float.Model.Format.binary32]
    · simp [-BitVec.toNat_append,
        Float.Model.UnpackedFloat.unpackSign, Float.Model.UnpackedFloat.unpackMantissa,
        Float.Model.Format.exponentBias, Float.Model.Format.binary32]
      rw [BitVec.toNat_append_eq_mul_add]
      rfl

theorem widened_components (order : Bool) (a b c d : U8) :
    widened order a b c d =
      (Float32.ofModel (Float32.Model.pack (components (wireBits order a b c d)))).toFloat := by
  rw [widened, components_exact]

private theorem concatenate_bytes (bits : BitVec 32) :
    bits.extractLsb' 24 8 ++ bits.extractLsb' 16 8 ++ bits.extractLsb' 8 8 ++ bits.extractLsb' 0 8 = bits := by
  bv_decide

theorem every_pattern (order : Bool) (bits : UInt32) : ∃ a b c d, wireBits order a b c d = bits := by
  let high : U8 := ⟨bits.toBitVec.extractLsb' 24 8⟩
  let middleHigh : U8 := ⟨bits.toBitVec.extractLsb' 16 8⟩
  let middleLow : U8 := ⟨bits.toBitVec.extractLsb' 8 8⟩
  let low : U8 := ⟨bits.toBitVec.extractLsb' 0 8⟩
  have same : UInt32.ofBitVec (high.bv ++ middleHigh.bv ++ middleLow.bv ++ low.bv) = bits := by
    apply UInt32.toBitVec_inj.mp
    exact concatenate_bytes bits.toBitVec
  cases order
  · exact ⟨low, middleLow, middleHigh, high, same⟩
  · exact ⟨high, middleHigh, middleLow, low, same⟩

#print axioms bit_cast
#print axioms components_exact
#print axioms every_pattern
#print axioms nan_input

end ProductionFloatRecord
