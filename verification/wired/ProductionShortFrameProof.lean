import ProductionWiredChecksumProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP wired_mbus_link_layer
open wired_mbus_link_layer.m_bus_core ProductionWiredChecksum

namespace ProductionShortFrame

def supportedFunction (byte : U8) : core.result.Result m_bus_core.Function m_bus_core.FrameError :=
  match byte.val with
  | 0x40 => .Ok (.SndNk false)
  | 0x44 => .Ok .SndNr
  | 0x53 => .Ok (.SndUd false)
  | 0x73 => .Ok (.SndUd true)
  | 0x5A => .Ok (.ReqUd1 false)
  | 0x7A => .Ok (.ReqUd1 true)
  | 0x5B => .Ok (.ReqUd2 false)
  | 0x7B => .Ok (.ReqUd2 true)
  | 0x08 => .Ok (.RspUd false false)
  | 0x18 => .Ok (.RspUd false true)
  | 0x28 => .Ok (.RspUd true false)
  | 0x38 => .Ok (.RspUd true true)
  | _ => .Err (.InvalidFunction byte)

theorem function_decoded (byte : U8) :
    m_bus_core.Function.Insts.CoreConvertTryFromU8FrameError.try_from byte =
      ok (supportedFunction byte) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> rfl

def wireAddress (byte : U8) : Address :=
  match byte.val with
  | 0 => .Uninitalized
  | 253 => .Secondary
  | 254 => .Broadcast true
  | 255 => .Broadcast false
  | _ => .Primary byte

theorem address_decoded (byte : U8) : Address.from byte = ok (wireAddress byte) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> rfl

def afterChecksum : List U8 → core.result.Result WiredFrame FrameError
  | [control, address, _, stop] =>
    if stop = 0x16#u8 then
      match supportedFunction control with
      | .Ok function => .Ok (.ShortFrame function (wireAddress address))
      | .Err error => .Err error
    else .Err .LengthShort
  | _ => .Err .LengthShort

def specifiedShortFrame (tail : List U8) : core.result.Result WiredFrame FrameError :=
  match specifiedOutcome tail with
  | .Err error => .Err error
  | .Ok () => afterChecksum tail

theorem short_frame_correct (fold : SliceFold) (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x10#u8 :: tail)
    (firstByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : wired_mbus_link_layer.core.slice.Slice.last data = ok data.val.getLast?) :
    WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data ⦃ result =>
      result = specifiedShortFrame tail ⦄ := by
  unfold WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [firstByte]
  rcases tail with _ | ⟨control, _ | ⟨address, rest⟩⟩
  all_goals simp [wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.slice.Slice.get, core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  · simp [specifiedShortFrame, specifiedOutcome]
  · simp [specifiedShortFrame, specifiedOutcome]
  split
  · contradiction
  · step with validate_checksum_correct fold as ⟨checked, checkEq⟩
    have checksum : checked = specifiedOutcome (control :: address :: rest) := by
      simpa [wire] using checkEq
    unfold specifiedShortFrame
    rw [← checksum]
    cases checked with
    | Err error => simp
    | Ok _ =>
      rcases rest with _ | ⟨received, _ | ⟨stop, _ | ⟨extra, more⟩⟩⟩
      all_goals simp [wire, afterChecksum, lastByte, function_decoded, address_decoded]
      have len : data.len = 5#usize := UScalar.eq_of_val_eq (by simp [wire])
      rw [ite_eq_left len]
      cases supportedFunction control <;> by_cases stopValid : stop = 0x16#u8 <;>
        simp [stopValid, spec_ok]
  · contradiction

#print axioms short_frame_correct

end ProductionShortFrame
