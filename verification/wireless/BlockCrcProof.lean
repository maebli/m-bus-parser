import WirelessCrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer WirelessCrc

namespace OmsFormatA

def blockValid (bytes : List U8) : Bool :=
  if h : bytes.length < 2 then false else
    let n := bytes.length - 2
    let high := bytes[n]'(by dsimp [n]; omega)
    let low := bytes[n + 1]'(by dsimp [n]; omega)
    decide (checksum (bytes.take n) = high.bv ++ low.bv)

private theorem bigEndian (high low : BitVec 8) :
    BitVec.fromLEBytes [low, high] = high ++ low := by
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil]
  change low.setWidth 16 ||| ((high ||| (0#8 <<< 8)).setWidth 16 <<< 8) = high ++ low
  simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
    (w'' := 16) (b := high) (b' := low)).symm

@[step] theorem block_correct (data : Slice U8) :
    valid_crc_block data ⦃ result => result = blockValid data.val ⦄ := by
  unfold valid_crc_block
  dsimp only
  split
  · simp [spec_ok, blockValid, show data.val.length < 2 by scalar_tac]
  · step
    step
    step
    step
    step
    step
    apply spec_bind (crc_correct _)
    intro computed crcPost
    change received.bv = BitVec.fromLEBytes [i4.bv, i2.bv] at received_post
    rw [bigEndian] at received_post
    have start : crc_index.val = data.val.length - 2 := by simpa using crc_index_post
    simp [spec_ok, U16.eq_equiv_bv_eq, crcPost, received_post, s_post, List.slice,
      blockValid, show ¬data.val.length < 2 by scalar_tac, i2_post, i4_post, i3_post, start]

#print axioms block_correct

end OmsFormatA
