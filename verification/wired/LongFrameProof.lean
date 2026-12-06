import FrameProof

open Aeneas Aeneas.Std Result WP
open m_bus_parser
open m_bus_parser.wired_mbus_link_layer WiredChecksum

namespace WiredFrames

def carries (control : U8) (function : m_bus_core.Function) (address : Address) (payload : List U8) :
    core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame f a s) =>
    control ≠ 83#u8 ∧ f = function ∧ a = address ∧ s.val = payload
  | .Ok (.ControlFrame f a s) =>
    control = 83#u8 ∧ f = function ∧ a = address ∧ s.val = payload
  | _ => False

private theorem checksumOnWire (body : List U8) (received stop : U8)
    (valid : received.val = byteSum body % 256) :
    specifiedOutcome (body ++ [received, stop]) = .Ok () := by
  simp [specifiedOutcome, List.getElem_append_right, valid]

theorem longFrame_payload (data : Slice U8) (length control address received : U8)
    (payload : List U8) (function : m_bus_core.Function)
    (bytes : data.val = [104#u8, length, length, 104#u8, control, address] ++ payload ++ [received, 22#u8])
    (lengthField : length.val = payload.length + 2)
    (checksumField : received.val = byteSum (control :: address :: payload) % 256)
    (supported : supportedFunction control = .Ok function) :
    parse data ⦃ carries control function (wireAddress address) payload ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, bytes, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
  intro result validated
  have tailEq : (data.drop 4#usize).val = (control :: address :: payload) ++ [received, 22#u8] := by
    simp [bytes]
  rw [tailEq, checksumOnWire _ _ _ checksumField] at validated
  subst result
  simp [lift, function_decoded, address_decoded, supported]
  step
  have sizeEq : payload.length + 2 + 1 + 1 + 1 + 1 + 1 + 1 = i1.val := by
    simp [lengthField] at i1_post
    omega
  simp [sizeEq]
  step
  have stopAt : data.val[i3.val]? = some (22#u8) := by
    rw [bytes, List.getElem?_append_right (by simp [bytes] at i3_post ⊢; omega)]
    simp [bytes] at i3_post ⊢
    rw [show i3.val - (payload.length + 6) = 1 by omega]
    rfl
  simp [bytes] at stopAt
  rw [stopAt]
  simp
  split <;> step
  all_goals
    have sliceEnd : i6.val = payload.length + 6 := by simp [bytes] at i6_post; omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, sliceEnd, bytes,
      Slice.length, List.slice, spec_ok, carries]

  · rfl
  · intro same
    exact (by assumption : control ≠ 83#u8) (UScalar.eq_of_val_eq same)

theorem long_validation_error (data : Slice U8) (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body)
    (error : m_bus_core.FrameError)
    (invalid : specifiedOutcome body = .Err error) :
    parse data ⦃ result => result = .Err error ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
  intro result checked
  have outcome : result = .Err error := by simpa [wire, invalid] using checked
  rw [outcome]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

theorem long_wrong_length (data : Slice U8) (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body)
    (valid : specifiedOutcome body = .Ok ())
    (wrong : first ≠ second ∨ body.length ≠ first.val + 2) :
    parse data ⦃ result => result = .Err .WrongLengthIndication ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
  intro result checked
  have outcome : result = .Ok () := by simpa [wire, valid] using checked
  rw [outcome]
  by_cases same : first.val = second.val
  · have mismatch : body.length ≠ first.val + 2 := wrong.resolve_left (not_not_intro (UScalar.eq_of_val_eq same))
    simp [lift, same]
    have upper : first.val < 256 := by scalar_tac
    step
    simp at i1_post
    have different : body.length + 1 + 1 + 1 + 1 ≠ i1.val := by omega
    simp [different, spec_ok]
  · simp [lift, same, spec_ok]

theorem long_wrong_stop (data : Slice U8) (length stop : U8) (body : List U8)
    (wire : data.val = [104#u8, length, length, 104#u8] ++ body ++ [stop])
    (valid : specifiedOutcome (body ++ [stop]) = .Ok ())
    (size : body.length = length.val + 1) (wrong : stop ≠ 22#u8) :
    parse data ⦃ result => result = .Err .InvalidStopByte ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
  intro result checked
  have outcome : result = .Ok () := by simpa [wire, valid] using checked
  rw [outcome]
  simp [lift]
  have upper : length.val < 256 := by scalar_tac
  step
  have sizeEq : (body ++ [stop]).length + 1 + 1 + 1 + 1 = i1.val := by
    simp at i1_post
    simp [size, i1_post]
  simp [List.length_append] at sizeEq
  simp [sizeEq]
  step
  have last : data.val[i3.val]? = some stop := by
    rw [wire, List.getElem?_append_right (by simp [wire] at i3_post ⊢; omega)]
    simp [wire] at i3_post ⊢
    simp [i3_post]
  simp [wire] at last
  rw [last]
  have bad : stop.val ≠ 22 := fun h => wrong (UScalar.eq_of_val_eq h)
  simp [bad, spec_ok]

#print axioms long_wrong_stop
#print axioms long_validation_error
#print axioms long_wrong_length

#print axioms longFrame_payload

end WiredFrames
