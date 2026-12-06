import FormatA
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace WiredFrames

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

end WiredFrames
