import ApplicationEntry
import AflHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.m_bus_core

namespace ApplicationEntry

theorem strict_afl_dispatch (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) :
    parse_application_layer_strict_afl data = UserDataBlock.parse_authenticated data true := by
  unfold parse_application_layer_strict_afl UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire]

theorem strict_afl_uses_header (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) :
    parse_application_layer_strict_afl data =
      Std.bind (authentication.AuthenticationHeader.parse_strict data) (fun parsed =>
        match parsed with
        | .Err error => ok (.Err error)
        | .Ok header => UserDataBlock.parse_authenticated_transport data header.transport true) := by
  rw [strict_afl_dispatch data tail wire]
  unfold UserDataBlock.parse_authenticated
  simp only [ite_true]
  congr 1
  funext parsed
  cases parsed <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem strict_afl_header_error (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) (error : ApplicationLayerError)
    (decoded : AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected data.val) = .Err error) :
    parse_application_layer_strict_afl data = ok (.Err error) := by
  simp [strict_afl_uses_header data tail wire, AflHeaderProof.parse_strict_error data error decoded]

theorem compatible_afl_header_error (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) (error : ApplicationLayerError)
    (decoded : AflHeaderProof.expected data.val = .Err error) :
    UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from data =
      ok (.Err error) := by
  have rejected := AflHeaderProof.parse_error data error decoded
  unfold UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from
    UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, UserDataBlock.parse_authenticated, rejected,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem strict_afl_preserves_compatible_header_error (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) (error : ApplicationLayerError)
    (decoded : AflHeaderProof.expected data.val = .Err error) :
    parse_application_layer_strict_afl data = ok (.Err error) := by
  apply strict_afl_header_error data tail wire error
  simp [AflHeaderProof.requireNoMessageLength, decoded]

theorem strict_afl_rejects_message_length (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) (header : AflHeaderProof.HeaderFields) (length : U16)
    (compatible : AflHeaderProof.expected data.val = .Ok header)
    (present : header.messageLength = some length) :
    parse_application_layer_strict_afl data = ok (.Err (.InvalidPayload (toStr "AFL message length"))) := by
  apply strict_afl_header_error data tail wire
  simp [AflHeaderProof.requireNoMessageLength, compatible, present]

theorem strict_afl_rejects_length_flag (data : Slice U8) (size low high control : U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: size :: low :: high :: control :: tail)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected data.val) = .Err error ∧
      parse_application_layer_strict_afl data = ok (.Err error) := by
  obtain ⟨error, decoded⟩ := AflHeaderProof.wire_length_flag_rejected size low high control tail flag
  rw [← wire] at decoded
  exact ⟨error, decoded, strict_afl_header_error data _ wire error decoded⟩

#print axioms strict_afl_dispatch
#print axioms strict_afl_uses_header
#print axioms compatible_afl_header_error
#print axioms strict_afl_preserves_compatible_header_error
#print axioms strict_afl_header_error
#print axioms strict_afl_rejects_message_length
#print axioms strict_afl_rejects_length_flag

end ApplicationEntry
