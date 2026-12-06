import ProductionTlsRecord
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode13

namespace ProductionTlsRecord

structure RecordBytes where
  contentType : TlsContentType
  version : List U8
  payload : List U8
  encoded : List U8
  remaining : List U8

def fields : core.result.Result (TlsRecord × Slice U8) Mode13Error →
    core.result.Result RecordBytes Mode13Error
  | .Err error => .Err error
  | .Ok (record, remaining) =>
    .Ok ⟨record.content_type, record.version.val, record.payload.val, record.encoded.val, remaining.val⟩

private def kindOf (byte : U8) : core.result.Result TlsContentType Mode13Error :=
  match byte with
  | 0#uscalar => .Ok .ChannelRequest
  | 20#uscalar => .Ok .ChangeCipherSpec
  | 21#uscalar => .Ok .Alert
  | 22#uscalar => .Ok .Handshake
  | 23#uscalar => .Ok .ApplicationData
  | _ => .Err .UnsupportedContentType

private def channel : TlsContentType → Bool
  | .ChannelRequest => true
  | _ => false

def expected (wire : List U8) : core.result.Result RecordBytes Mode13Error :=
  match wire with
  | kind :: major :: minor :: high :: low :: rest =>
    match kindOf kind with
    | .Err error => .Err error
    | .Ok content =>
      let length := low.val + 256 * high.val
      if channel content && (major != 0#u8 || minor != 0#u8 || length != 0) then
        .Err .InvalidConfiguration
      else if !channel content && (major != 3#u8 || minor != 3#u8) then .Err .UnsupportedVersion
      else if length > 18432 then .Err .InvalidDataLength
      else if length > rest.length then .Err .IncompleteRecord
      else .Ok ⟨content, [major, minor], rest.take length, wire.take (5 + length), rest.drop length⟩
  | _ => .Err .IncompleteRecord

private theorem kind_exact (byte : U8) : proof_tls_content_type byte = ok (kindOf byte) := by
  unfold proof_tls_content_type kindOf
  split <;> simp_all

private theorem word_value (high low : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [high, low])).val =
      low.val + 256 * high.val := by
  have big : core.num.U16.from_be_bytes (Array.make 2#usize [high, low]) =
      core.num.U16.from_le_bytes (Array.make 2#usize [low, high]) := rfl
  rw [big]
  exact (spec_ok (core.num.U16.from_le_bytes (Array.make 2#usize [low, high]))).mp
    (WireBytes.littleEndianWord low high)

private theorem length_value (high low : U8) :
    (core.convert.num.FromUsizeU16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [high, low]))).val =
      low.val + 256 * high.val := by
  change (UScalar.cast .Usize (core.num.U16.from_be_bytes (Array.make 2#usize [high, low]))).val = _
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
  · exact word_value high low
  · exact Nat.le_trans (by decide : 16 ≤ 32) System.Platform.le_numBits


attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2500000 in
theorem exact (input : Slice U8) : parse_record input ⦃ parsed => fields parsed = expected input.val ⦄ := by
  rcases wire : input.val with _ | ⟨kind, _ | ⟨major, _ | ⟨minor, _ | ⟨high, _ | ⟨low, rest⟩⟩⟩⟩⟩
  all_goals simp [parse_record, Slice.index_usize, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    wire, expected, fields, spec_ok, kind_exact]
  have full : ¬ rest.length + 1 + 1 + 1 + 1 + 1 < 5 := by omega
  simp only [full, ↓reduceIte, lift, bind_ok]
  cases decoded : kindOf kind with
  | Err error => simp [fields, spec_ok]
  | Ok content =>
    let len := core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes (Array.make 2#usize [high, low]))
    have little : len.val = low.val + 256 * high.val := length_value high low
    have restEq : (input.drop 5#usize).val = rest := by simp [wire]
    have limit : len.val + 5 ≤ Usize.max := by
      have a : high.val < 256 := by scalar_tac
      have b : low.val < 256 := by scalar_tac
      have c : 65541 ≤ Usize.max := by scalar_tac
      omega
    generalize totalSum : (5#usize + len : Result Usize) = total
    have added := Usize.add_spec (x := 5#usize) (y := len) (by change 5 + len.val ≤ Usize.max; omega)
    rw [totalSum] at added
    cases total using Result.cases <;> simp at added
    rename_i total
    have zero : len = 0#usize ↔ len.val = 0 := by
      exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
    have bigger : (18432#usize < len) ↔ 18432 < len.val := by scalar_tac
    by_cases fit : len.val ≤ rest.length
    all_goals
      cases content <;>
        simp [TlsContentType.Insts.CoreCmpPartialEqTlsContentType.eq,
          TlsContentType.read_discriminant, channel, fields, core.slice.Slice.get,
          core.slice.index.SliceIndexRangeToUsizeSlice.get,
          core.slice.index.SliceIndexRangeFromUsizeSlice.get, Slice.length,
          restEq, wire, spec_ok, totalSum, len, little, zero, bigger, fit,
          List.slice, Nat.not_le_of_gt]
      all_goals split_ifs <;> simp_all
      all_goals simp_all [word_value]
      all_goals omega

theorem remaining_shorter (wire : List U8) (record : RecordBytes)
    (parsed : expected wire = .Ok record) : record.remaining.length < wire.length := by
  rcases wire with _ | ⟨kind, _ | ⟨major, _ | ⟨minor, _ | ⟨high, _ | ⟨low, rest⟩⟩⟩⟩⟩
  all_goals simp only [expected] at parsed
  all_goals try contradiction
  repeat' first | contradiction | (solve | cases parsed; simp; omega) | split at parsed

theorem record_partition (wire : List U8) (record : RecordBytes)
    (parsed : expected wire = .Ok record) : record.encoded ++ record.remaining = wire := by
  rcases wire with _ | ⟨kind, _ | ⟨major, _ | ⟨minor, _ | ⟨high, _ | ⟨low, rest⟩⟩⟩⟩⟩
  all_goals simp only [expected] at parsed
  all_goals try contradiction
  repeat' first | contradiction | (solve | cases parsed; simp [List.take_append_drop]) | split at parsed

#print axioms record_partition
#print axioms remaining_shorter
#print axioms exact

end ProductionTlsRecord
