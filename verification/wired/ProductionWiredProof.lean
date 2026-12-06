import ProductionShortFrameProof

open Aeneas Aeneas.Std Result WP wired_mbus_link_layer
open wired_mbus_link_layer.m_bus_core ProductionWiredChecksum ProductionShortFrame

namespace ProductionWired

noncomputable abbrev parse := WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from

def prefixResult : List U8 → Option (core.result.Result WiredFrame FrameError)
  | [] => some (.Err .EmptyData)
  | first :: rest =>
    if first = 0xE5#u8 then some (.Ok (.SingleCharacter 0xE5#u8))
    else match rest with
    | [] | [_] => some (.Err .LengthShort)
    | _ :: _ :: body =>
      if first = 0x68#u8 then
        match body with
        | [] => some (.Err .LengthShort)
        | marker :: _ => if marker = 0x68#u8 then none else some (.Err .InvalidStartByte)
      else if first = 0x10#u8 then none else some (.Err .InvalidStartByte)

set_option maxHeartbeats 1500000 in
theorem prefix_result (input : Slice U8) (expected : core.result.Result WiredFrame FrameError)
    (firstByte : wired_mbus_link_layer.core.slice.Slice.first input = ok input.val.head?)
    (decided : prefixResult input.val = some expected) : parse input = ok expected := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [firstByte]
  rcases wire : input.val with _ | ⟨first, rest⟩
  · simp [wire, prefixResult] at decided
    subst expected
    simp [wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  by_cases ack : first = 0xE5#u8
  · subst first
    simp [wire, prefixResult] at decided
    subst expected
    simp [wire, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  rcases rest with _ | ⟨second, _ | ⟨third, tail⟩⟩
  all_goals simp [wire, prefixResult, ack] at decided
  all_goals simp [wire, ack, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, core.slice.Slice.get, core.slice.index.Usize.get]
  all_goals try exact decided
  have longLiteral : (104#8#uscalar : U8) = 0x68#u8 := rfl
  have shortLiteral : (16#8#uscalar : U8) = 0x10#u8 := rfl
  split
  · rcases tail with _ | ⟨marker, rest⟩
    · simpa [longLiteral] using decided
    · by_cases repeated : marker = 0x68#u8
      · simp [longLiteral, repeated] at decided
      · have mismatched : marker.val ≠ 104 := fun same => repeated (UScalar.eq_of_val_eq same)
        simpa [longLiteral, repeated, mismatched] using decided
  · simp [shortLiteral] at decided
  · rename_i _ other
    have notLong : first ≠ 0x68#u8 := by intro h; subst first; contradiction
    have notShort : first ≠ 0x10#u8 := by intro h; subst first; contradiction
    simpa [notLong, notShort] using decided

#print axioms prefix_result

theorem long_validation_error (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body)
    (error : m_bus_core.FrameError)
    (invalid : specifiedOutcome body = .Err error) :
    parse data ⦃ result => result = .Err error ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [headByte]
  simp [wire, core.option.Option.ok_or, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validate_checksum_correct fold (data.drop 4#usize))
  intro result checked
  have outcome : result = .Err error := by simpa [wire, invalid] using checked
  rw [outcome]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

theorem long_wrong_length (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body)
    (valid : specifiedOutcome body = .Ok ())
    (wrong : first ≠ second ∨ body.length ≠ first.val + 2) :
    parse data ⦃ result => result = .Err .WrongLengthIndication ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [headByte]
  simp [wire, core.option.Option.ok_or, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validate_checksum_correct fold (data.drop 4#usize))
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


theorem long_wrong_stop (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : wired_mbus_link_layer.core.slice.Slice.last data = ok data.val.getLast?)
    (length stop : U8) (body : List U8)
    (wire : data.val = [104#u8, length, length, 104#u8] ++ body ++ [stop])
    (valid : specifiedOutcome (body ++ [stop]) = .Ok ())
    (size : body.length = length.val + 1) (wrong : stop ≠ 22#u8) :
    parse data ⦃ result => result = .Err .InvalidStopByte ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [headByte]
  simp [wire, core.option.Option.ok_or, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (validate_checksum_correct fold (data.drop 4#usize))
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
  have bad : stop.val ≠ 22 := fun h => wrong (UScalar.eq_of_val_eq h)
  have last : data.val.getLast? = some stop := by rw [wire, List.getLast?_concat]
  simp [lastByte, last, bad, spec_ok]

def carries (control : U8) (function : m_bus_core.Function) (address : Address) (payload : List U8) :
    core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame f a s) =>
    control ≠ 83#u8 ∧ f = function ∧ a = address ∧ s.val = payload
  | .Ok (.ControlFrame f a s) =>
    control = 83#u8 ∧ f = function ∧ a = address ∧ s.val = payload
  | _ => False

inductive Prediction where
  | exact (result : core.result.Result WiredFrame m_bus_core.FrameError)
  | payload (control : U8) (function : m_bus_core.Function) (address : Address) (bytes : List U8)

def Prediction.agrees : Prediction → core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .exact expected => fun result => result = expected
  | .payload control function address bytes => carries control function address bytes

private def fields (content : List U8) (received : U8) : Prediction :=
  let control := content.headD received
  match supportedFunction control with
  | .Err error => .exact (.Err error)
  | .Ok function =>
    match content with
    | _ :: address :: payload => .payload control function (wireAddress address) payload
    | _ => .exact (.Err .LengthShort)

private theorem fields_correct (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : wired_mbus_link_layer.core.slice.Slice.last data = ok data.val.getLast?)
    (length received : U8) (content : List U8)
    (wire : data.val = [104#u8, length, length, 104#u8] ++ content ++ [received, 22#u8])
    (size : length.val = content.length) (valid : specifiedOutcome (content ++ [received, 22#u8]) = .Ok ()) :
    parse data ⦃ (fields content received).agrees ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  rw [headByte]
  simp [wire, core.option.Option.ok_or, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  apply spec_bind (validate_checksum_correct fold (data.drop 4#usize))
  intro result checked
  have ok : result = .Ok () := by simpa [wire, valid] using checked
  rw [ok]
  simp [lift]
  have upper : length.val < 256 := by scalar_tac
  step
  have fullSize : content.length + 2 + 1 + 1 + 1 + 1 = i1.val := by
    simp at i1_post
    omega
  simp [fullSize]
  have last : data.val.getLast? = some 22#u8 := by rw [wire, List.getLast?_append]; rfl
  simp [lastByte, last]
  rcases content with _ | ⟨control, _ | ⟨address, payload⟩⟩
  all_goals simp [fields, function_decoded, address_decoded]
  all_goals split <;> split <;> simp_all [spec_ok, Prediction.agrees]
  all_goals
    step
    simp [wire] at i3_post
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, i3_post, wire, Slice.length,
      List.slice, spec_ok, carries]
  · rfl
  · assumption

def longPrediction (first second : U8) (body : List U8) : Prediction :=
  match specifiedOutcome body with
  | .Err error => .exact (.Err error)
  | .Ok () =>
    if first ≠ second ∨ body.length ≠ first.val + 2 then .exact (.Err .WrongLengthIndication)
    else if body.getLast? ≠ some 22#u8 then .exact (.Err .InvalidStopByte)
    else fields body.dropLast.dropLast (body.dropLast.getLastD 0#u8)

theorem long_correct (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : wired_mbus_link_layer.core.slice.Slice.last data = ok data.val.getLast?)
    (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body) :
    parse data ⦃ (longPrediction first second body).agrees ⦄ := by
  unfold longPrediction
  cases checked : specifiedOutcome body with
  | Err error => exact long_validation_error fold data headByte first second body wire error checked
  | Ok value =>
    cases value
    by_cases wrong : first ≠ second ∨ body.length ≠ first.val + 2
    · rw [ite_eq_left wrong]
      exact long_wrong_length fold data headByte first second body wire checked wrong
    simp only [wrong, ↓reduceIte]
    push Not at wrong
    obtain ⟨rfl, count⟩ := wrong
    have two : 2 ≤ body.length := by omega
    obtain ⟨content, received, stop, rfl⟩ : ∃ (content : List U8) (received stop : U8),
        body = content ++ [received, stop] := by
      induction body using List.reverseRecOn with
      | nil => simp at two
      | append_singleton init stop ih =>
        induction init using List.reverseRecOn with
        | nil => simp at two
        | append_singleton content received ih => exact ⟨content, received, stop, by simp⟩
    by_cases good : stop = 22#u8
    · subst stop
      simpa [Prediction.agrees] using fields_correct fold data headByte lastByte first received content
        (by simpa using wire) (by simp at count; omega) checked
    · simpa [good, Prediction.agrees] using long_wrong_stop fold data headByte lastByte first stop (content ++ [received])
        (by simpa using wire) (by simpa using checked) (by simp at count ⊢; omega) good


def predict (bytes : List U8) : Prediction :=
  match prefixResult bytes with
  | some result => .exact result
  | none =>
    match bytes with
    | first :: a :: b :: marker :: body =>
      if first = 0x68#u8 then longPrediction a b body
      else .exact (specifiedShortFrame (a :: b :: marker :: body))
    | _ :: tail => .exact (specifiedShortFrame tail)
    | [] => .exact (.Err .EmptyData)

theorem parse_correct (fold : SliceFold) (data : Slice U8)
    (headByte : wired_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : wired_mbus_link_layer.core.slice.Slice.last data = ok data.val.getLast?) :
    parse data ⦃ (predict data.val).agrees ⦄ := by
  cases decided : prefixResult data.val with
  | some result =>
    rw [prefix_result data result headByte decided]
    simp [predict, decided, Prediction.agrees, spec_ok]
  | none =>
    rcases wire : data.val with _ | ⟨first, _ | ⟨a, _ | ⟨b, rest⟩⟩⟩
    all_goals simp [wire, prefixResult] at decided
    all_goals try split at decided <;> contradiction
    by_cases isAck : first = 0xE5#u8
    · simp [isAck] at decided
    by_cases isLong : first = 0x68#u8
    · subst first
      rcases rest with _ | ⟨marker, body⟩
      · simp at decided
      · by_cases correct : marker = 0x68#u8
        · subst marker
          simpa [wire, predict, prefixResult] using long_correct fold data headByte lastByte a b body wire
        · simp [correct] at decided
    · have short : first = 0x10#u8 := by
        by_contra other
        simp [isAck, isLong, other] at decided
      subst first
      cases rest with
      | nil =>
        simpa [wire, predict, prefixResult, Prediction.agrees] using
          short_frame_correct fold data [a, b] wire headByte lastByte
      | cons next tail =>
        simpa [wire, predict, prefixResult, Prediction.agrees] using
          short_frame_correct fold data (a :: b :: next :: tail) wire headByte lastByte

#print axioms parse_correct

end ProductionWired
