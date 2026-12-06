import Aeneas

open Aeneas Aeneas.Std Result WP

namespace WireBytes

theorem littleEndianWord (low high : U8) :
    lift (core.num.U16.from_le_bytes (Array.make 2#usize [low, high]))
      ⦃ word => word.val = low.val + 256 * high.val ⦄ := by
  apply spec_mono (core.num.U16.from_le_bytes.step_spec _)
  intro i i_post
  change i.bv = BitVec.fromLEBytes [low.bv, high.bv] at i_post
  have bytes (lo hi : BitVec 8) : BitVec.fromLEBytes [lo, hi] = hi ++ lo := by
    simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil]
    change lo.setWidth 16 ||| ((hi ||| (0#8 <<< 8)).setWidth 16 <<< 8) = hi ++ lo
    simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
      (w'' := 16) (b := hi) (b' := lo)).symm
  rw [bytes] at i_post
  have valEq := congrArg BitVec.toNat i_post
  rw [BitVec.toNat_append_eq_mul_add] at valEq
  simpa [Nat.add_comm, Nat.mul_comm] using valEq

end WireBytes
