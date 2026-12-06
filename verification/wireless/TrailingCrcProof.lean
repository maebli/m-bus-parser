import BlockCrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

def trailingCrcOffset (wire : List U8) : Option Nat :=
  if 12 ≤ wire.length && blockValid wire then some (wire.length - 2) else none

theorem trailing_frame_crc_start_correct (data : Slice U8) :
    trailing_frame_crc_start data ⦃ offset => offset.map (fun value => value.val) = trailingCrcOffset data.val ⦄ := by
  unfold trailing_frame_crc_start
  dsimp only
  split
  · simp [spec_ok, trailingCrcOffset, show ¬12 ≤ data.val.length by scalar_tac]
  · have long : 12 ≤ data.val.length := by scalar_tac
    step
    cases b with
    | false => simp [spec_ok, trailingCrcOffset, ← b_post]
    | true =>
      simp only [↓reduceIte]
      step
      simp [trailingCrcOffset, long, ← b_post, i2_post]

#print axioms trailing_frame_crc_start_correct

end OmsFormatA
