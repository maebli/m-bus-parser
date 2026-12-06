import WirelessOnWireCrc

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace ProductionWireless

def hasTrailingCrc (bytes : List U8) : Bool :=
  let count := bytes.length - 2
  decide (12 ≤ bytes.length ∧ WirelessCrc.checksum (bytes.take count) =
    bytes[count]!.bv ++ bytes[count + 1]!.bv)

def ThenSomeLaw : Prop := ∀ (keep : Bool) (value : Usize),
    wireless_mbus_link_layer.core.bool.Bool.then_some keep value = ok (if keep then some value else none)

private theorem checksum_bytes (high low : BitVec 8) :
    BitVec.fromLEBytes [low, high] = high ++ low := by
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil]
  change low.setWidth 16 ||| ((high ||| (0#8 <<< 8)).setWidth 16 <<< 8) = high ++ low
  simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
    (w'' := 16) (b := high) (b' := low)).symm

theorem trailing_crc (data : Slice U8) (law : ThenSomeLaw)
    (assumeTrue : wireless_mbus_link_layer.core.intrinsics.assume true = ok ()) :
    trailing_frame_crc_start data ⦃ offset => offset.map UScalar.val =
      (if hasTrailingCrc data.val then some (data.val.length - 2) else none) ⦄ := by
  unfold trailing_frame_crc_start
  have sub := Usize.checked_sub_bv_spec data.len 2#usize
  cases reduced : Usize.checked_sub data.len 2#usize with
  | none =>
    simp only [reduced] at sub
    have short : ¬12 ≤ data.val.length := by scalar_tac
    simp [lift, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      TrustedRustStdModel.option_never_discriminant_zero, hasTrailingCrc, reduced, short, assumeTrue, spec_ok]
  | some last =>
    simp only [reduced] at sub
    simp only [lift, reduced, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    split
    · have short : ¬12 ≤ data.val.length := by scalar_tac
      simp [spec_ok, hasTrailingCrc, short]
    · have long : 12 ≤ data.val.length := by scalar_tac
      have index : last.val = data.val.length - 2 := by simpa using sub.2.1
      step
      step
      step
      step
      apply spec_bind (WirelessCrc.crc_correct _)
      intro actual checksum
      rw [law]
      let expected := core.num.U16.from_be_bytes (Array.make 2#usize [i1, i3])
      have stored : expected.bv = i1.bv ++ i3.bv := by
        change BitVec.fromLEBytes [i3.bv, i1.bv] = i1.bv ++ i3.bv
        exact checksum_bytes _ _
      have actualMatches : (actual = expected) ↔ hasTrailingCrc data.val := by
        simp [hasTrailingCrc, long, U16.eq_equiv_bv_eq, checksum, stored, s_post, List.slice,
          i1_post, i3_post, i2_post, index, getElem!_pos, show data.val.length - 2 < data.val.length by omega,
          show data.val.length - 2 + 1 < data.val.length by omega]
      change (ok (if decide (actual = expected) then some last else none)) ⦃ _ ⦄
      by_cases same : actual = expected
      · simp [same, actualMatches.mp same, index, spec_ok]
      · have invalid : hasTrailingCrc data.val = false := by simpa using mt actualMatches.mpr same
        simp [same, invalid, spec_ok]

#print axioms trailing_crc

end ProductionWireless
