import FrameProof

open Aeneas Aeneas.Std Result WP
open m_bus_parser
open m_bus_parser.wired_mbus_link_layer WiredChecksum

namespace WiredFrames

def shortFrameOutcome (control address received stop : U8) :
    core.result.Result WiredFrame m_bus_core.FrameError :=
  let sum := U8.ofNatCore ((control.val + address.val) % 256) (by apply Nat.mod_lt; decide)
  if received ≠ sum then .Err (.WrongChecksum received sum)
  else if stop ≠ 22#u8 then .Err .LengthShort
  else match supportedFunction control with
    | .Ok function => .Ok (.ShortFrame function (wireAddress address))
    | .Err error => .Err error

theorem shortFrame_decoded (data : Slice U8) (control address received stop : U8)
    (bytes : data.val = [16#u8, control, address, received, stop]) :
    parse data ⦃ result => result = shortFrameOutcome control address received stop ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.length, Slice.index_usize, bytes,
    core.slice.Slice.get, core.slice.index.Usize.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validateChecksum_correct (data.drop 1#usize))
  intro result validated
  have lengthEq : data.len = 5#usize := by apply UScalar.eq_of_val_eq; simp [bytes]
  simp [specifiedOutcome, bytes, byteSum] at validated
  subst result
  simp [lengthEq, function_decoded, address_decoded, shortFrameOutcome,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  cases h : supportedFunction control <;>
    by_cases checksumEq : received = U8.ofNatCore ((control.val + address.val) % 256) (by apply Nat.mod_lt; decide) <;>
    by_cases stopEq : stop = 22#u8 <;> simp_all [spec_ok]

def rejected (result : core.result.Result WiredFrame m_bus_core.FrameError) : Prop :=
  match result with
  | .Err _ => True
  | .Ok _ => False

theorem shortFrame_wrongLength_error (data : Slice U8) (tail : List U8)
    (bytes : data.val = 16#u8 :: tail) (wrong : tail.length ≠ 4) :
    parse data ⦃ result => result = .Err (match specifiedOutcome tail with
      | .Err error => error
      | .Ok _ => .LengthShort) ⦄ := by
  have lengthNe : data.len ≠ 5#usize := by
    intro equal
    have := congrArg UScalar.val equal
    simp [bytes] at this
    omega
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rcases tail with _ | ⟨control, _ | ⟨address, rest⟩⟩ <;>
    simp [core.slice.Slice.is_empty, Slice.index_usize, bytes, core.slice.Slice.get,
      core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      core.result.Result.Insts.CoreOpsTry.branch, lengthNe,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, spec_ok]
  all_goals try solve | rfl
  apply spec_bind (validateChecksum_correct (data.drop 1#usize))
  intro result checked
  have same : result = specifiedOutcome (control :: address :: rest) := by simpa [bytes] using checked
  cases result <;> simp [← same, spec_ok]

theorem shortFrame_wrongLength (data : Slice U8) (tail : List U8)
    (bytes : data.val = 16#u8 :: tail) (wrong : tail.length ≠ 4) :
    parse data ⦃ rejected ⦄ :=
  spec_mono (shortFrame_wrongLength_error data tail bytes wrong) (by rintro _ rfl; trivial)

#print axioms shortFrame_wrongLength_error
#print axioms shortFrame_decoded
#print axioms shortFrame_wrongLength

end WiredFrames
