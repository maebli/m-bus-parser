import ShortFrameProof

open Aeneas Aeneas.Std Result WP
open m_bus_parser
open m_bus_parser.wired_mbus_link_layer WiredFrames WiredChecksum

namespace WiredFrames

theorem longPrefix_terminates (data : Slice U8) (l1 l2 : U8) (rest : List U8)
    (bytes : data.val = 104#u8 :: l1 :: l2 :: 104#u8 :: rest) : parse data ⦃ _ => True ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, bytes, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
  intro outcome _
  cases outcome with
  | Err error => simp [spec_ok]
  | Ok value =>
    simp [lift]
    by_cases same : l1.val = l2.val
    · simp [same]
      have upper : l1.val < 256 := by scalar_tac
      step
      split
      · step
        have bounded : i3.val < (104#u8 :: l1 :: l2 :: 104#u8 :: rest).length := by
          simpa [bytes] using (show i3.val < data.val.length by scalar_tac)
        rw [List.getElem?_eq_getElem bounded]
        by_cases stop : ((104#u8 :: l1 :: l2 :: 104#u8 :: rest)[i3.val]'bounded).val = 22
        · simp [stop]
          cases hc : rest[0]? <;> simp [spec_ok]
          cases ha : rest[1]? <;> simp [spec_ok]
          rename_i control address
          cases hf : supportedFunction control <;> split <;>
            simp_all [function_decoded, address_decoded, spec_ok]
          all_goals
            step
            simp only [core.slice.index.SliceIndexRangeUsizeSlice.get]
            split <;> simp [spec_ok]
        · simp [stop, spec_ok]
      · simp [spec_ok]
    · simp [same, spec_ok]

def markersValid (bytes : List U8) : core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame ..) | .Ok (.ControlFrame ..) =>
    bytes[0]? = some 104#u8 ∧ bytes[3]? = some 104#u8
  | _ => True

theorem wrongRepeatedStart_rejected (data : Slice U8) (l1 l2 marker : U8) (rest : List U8)
    (bytes : data.val = 104#u8 :: l1 :: l2 :: marker :: rest) (wrong : marker ≠ 104#u8) :
    parse data ⦃ result => result = .Err .InvalidStartByte ⦄ := by
  have invalid : marker.val ≠ 104 := fun h => wrong (UScalar.eq_of_val_eq h)
  simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
    core.slice.Slice.is_empty, Slice.index_usize, bytes, core.slice.Slice.get,
    core.slice.index.Usize.get, core.result.Result.Insts.CoreOpsTry.branch, invalid]
  exact (spec_ok _).2 rfl

set_option maxHeartbeats 800000 in
theorem missingRepeatedStart_rejected (data : Slice U8) (tail : List U8)
    (bytes : data.val = 104#u8 :: tail) (missing : tail.length < 3) :
    parse data ⦃ result => result = .Err .LengthShort ⦄ := by
  rcases tail with _ | ⟨l1, _ | ⟨l2, _ | ⟨x, xs⟩⟩⟩
  all_goals try solve | simp at missing; omega
  all_goals simp [bytes, parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
    core.slice.Slice.is_empty, Slice.index_usize, core.slice.Slice.get, core.slice.index.Usize.get,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, spec_ok]
  exact (spec_ok _).2 rfl

theorem longAndControlFrames_haveBothMarkers (data : Slice U8) : parse data ⦃ markersValid data.val ⦄ := by
  rcases bytes : data.val with _ | ⟨start, tail⟩
  · exact spec_mono (empty_rejected data bytes) (by rintro _ rfl; trivial)
  by_cases ack : start = 229#u8
  · subst start
    simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
      core.slice.Slice.is_empty, Slice.index_usize, bytes, spec_ok, markersValid]
  by_cases short : start = 16#u8
  · subst start
    by_cases length : tail.length = 4
    · obtain ⟨control, address, received, last, rfl⟩ :
          ∃ c a r l, tail = [c, a, r, l] := by
        rcases tail with _ | ⟨c, _ | ⟨a, _ | ⟨r, _ | ⟨l, _ | ⟨x, xs⟩⟩⟩⟩⟩ <;> simp_all
      apply spec_mono (shortFrame_decoded data _ _ _ _ bytes)
      rintro _ rfl
      unfold shortFrameOutcome
      dsimp only
      split <;> try trivial
      split <;> try trivial
      cases supportedFunction control <;> trivial
    · exact spec_mono (shortFrame_wrongLength data tail bytes length) (by intro r h; cases r <;> simp_all [rejected, markersValid])
  rcases tail with _ | ⟨l1, _ | ⟨l2, rest⟩⟩
  all_goals try solve
    | simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
        core.slice.Slice.is_empty, Slice.index_usize, bytes, ack, core.slice.Slice.get,
        core.slice.index.Usize.get, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok, markersValid]
  by_cases long : start = 104#u8
  · subst start
    cases rest with
    | nil =>
      simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
        core.slice.Slice.is_empty, Slice.index_usize, bytes, core.slice.Slice.get,
        core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact (spec_ok _).2 trivial
    | cons marker rest =>
      by_cases repeated : marker = 104#u8
      · subst marker
        apply spec_mono (longPrefix_terminates data _ _ _ bytes)
        intro r _
        cases r with
        | Err => trivial
        | Ok f => cases f <;> simp [markersValid]
      · exact spec_mono (wrongRepeatedStart_rejected data _ _ _ _ bytes repeated) (by rintro _ rfl; trivial)
  · simp [parse, WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from,
      core.slice.Slice.is_empty, Slice.index_usize, bytes, ack, core.slice.Slice.get,
      core.slice.index.Usize.get, core.result.Result.Insts.CoreOpsTry.branch]
    split <;> first
      | exact False.elim (long rfl)
      | exact False.elim (short rfl)
      | exact (spec_ok _).2 trivial

theorem parse_terminates (data : Slice U8) : parse data ⦃ _ => True ⦄ :=
  spec_mono (longAndControlFrames_haveBothMarkers data) (by simp)

#print axioms longAndControlFrames_haveBothMarkers
#print axioms parse_terminates

end WiredFrames
