import ChecksumProof
import RootFunctionProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP
open m_bus_parser
open m_bus_parser.wired_mbus_link_layer

namespace WiredFrames
abbrev parse := WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from

theorem empty_rejected (data : Slice U8) (empty : data.val = []) :
    parse data ⦃ result => result = .Err .EmptyData ⦄ := by
  simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
    core.slice.Slice.is_empty, Slice.length, empty, spec_ok]

theorem acknowledgement_prefix (data : Slice U8) (suffix : List U8)
    (bytes : data.val = 229#u8 :: suffix) :
    parse data ⦃ result => result = .Ok (.SingleCharacter 229#u8) ⦄ := by
  simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
    core.slice.Slice.is_empty, Slice.index_usize, bytes, spec_ok]

theorem acknowledgement_accepted (data : Slice U8) (bytes : data.val = [229#u8]) :
    parse data ⦃ result => result = .Ok (.SingleCharacter 229#u8) ⦄ :=
  acknowledgement_prefix data [] bytes

theorem unknown_start (data : Slice U8) (start : U8) (tail : List U8)
    (bytes : data.val = start :: tail) (ack : start ≠ 229#u8)
    (short : start ≠ 16#u8) (long : start ≠ 104#u8) :
    parse data ⦃ result => result = .Err (if tail.length < 2 then .LengthShort else .InvalidStartByte) ⦄ := by
  rcases tail with _ | ⟨second, _ | ⟨third, rest⟩⟩
  all_goals simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
    core.slice.Slice.is_empty, Slice.index_usize, bytes, ack, core.slice.Slice.get,
    core.slice.index.Usize.get, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, spec_ok]
  split <;> first
    | exact False.elim (long rfl)
    | exact False.elim (short rfl)
    | exact (spec_ok _).2 rfl

#print axioms acknowledgement_prefix
#print axioms unknown_start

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

end WiredFrames
