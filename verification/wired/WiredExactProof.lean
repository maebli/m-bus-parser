import TotalProof
import LongFrameProof

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_parser.wired_mbus_link_layer WiredChecksum

namespace WiredFrames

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

private theorem fields_correct (data : Slice U8) (length received : U8) (content : List U8)
    (wire : data.val = [104#u8, length, length, 104#u8] ++ content ++ [received, 22#u8])
    (size : length.val = content.length) (valid : specifiedOutcome (content ++ [received, 22#u8]) = .Ok ()) :
    parse data ⦃ (fields content received).agrees ⦄ := by
  unfold parse WiredFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, core.slice.Slice.get,
    core.slice.index.Usize.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  apply spec_bind (validateChecksum_correct (data.drop 4#usize))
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
  step
  have stop : data.val[i3.val]? = some (22#u8) := by
    rw [wire, List.getElem?_append_right (by simp [wire] at i3_post ⊢; omega)]
    simp [wire] at i3_post ⊢
    rw [show i3.val - (content.length + 1 + 1 + 1 + 1) = 1 by omega]
    rfl
  simp [wire] at stop
  rw [stop]
  rcases content with _ | ⟨control, _ | ⟨address, payload⟩⟩
  all_goals simp [fields, function_decoded, address_decoded]
  all_goals split <;> split <;> simp_all [spec_ok, Prediction.agrees]
  all_goals
    step
    simp [wire] at i6_post
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, i6_post, wire, Slice.length,
      List.slice, spec_ok, carries]
  · rfl
  · assumption

private def longPrediction (first second : U8) (body : List U8) : Prediction :=
  match specifiedOutcome body with
  | .Err error => .exact (.Err error)
  | .Ok () =>
    if first ≠ second ∨ body.length ≠ first.val + 2 then .exact (.Err .WrongLengthIndication)
    else if body.getLast? ≠ some 22#u8 then .exact (.Err .InvalidStopByte)
    else fields body.dropLast.dropLast (body.dropLast.getLastD 0#u8)

private theorem long_correct (data : Slice U8) (first second : U8) (body : List U8)
    (wire : data.val = 104#u8 :: first :: second :: 104#u8 :: body) :
    parse data ⦃ (longPrediction first second body).agrees ⦄ := by
  unfold longPrediction
  cases checked : specifiedOutcome body with
  | Err error => exact long_validation_error data first second body wire error checked
  | Ok value =>
    cases value
    by_cases wrong : first ≠ second ∨ body.length ≠ first.val + 2
    · rw [ite_eq_left wrong]
      exact long_wrong_length data first second body wire checked wrong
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
      simpa [Prediction.agrees] using fields_correct data first received content
        (by simpa using wire) (by simp at count; omega) checked
    · simpa [good, Prediction.agrees] using long_wrong_stop data first stop (content ++ [received])
        (by simpa using wire) (by simpa using checked) (by simp at count ⊢; omega) good

private def shortPrediction (tail : List U8) : Prediction :=
  match tail with
  | [control, address, received, stop] => .exact (shortFrameOutcome control address received stop)
  | _ => .exact (.Err (match specifiedOutcome tail with
    | .Err error => error
    | .Ok () => .LengthShort))

private theorem short_correct (data : Slice U8) (tail : List U8) (wire : data.val = 16#u8 :: tail) :
    parse data ⦃ (shortPrediction tail).agrees ⦄ := by
  unfold shortPrediction
  split
  · exact shortFrame_decoded data _ _ _ _ wire
  · rename_i mismatch
    apply shortFrame_wrongLength_error data tail wire
    intro len
    rcases tail with _ | ⟨c, _ | ⟨a, _ | ⟨r, _ | ⟨s, _ | ⟨b, rest⟩⟩⟩⟩⟩ <;> simp_all
    exact mismatch c a r s rfl rfl rfl rfl

def predict (wire : List U8) : Prediction :=
  match wire with
  | [] => .exact (.Err .EmptyData)
  | start :: tail =>
    if start = 229#u8 then .exact (.Ok (.SingleCharacter 229#u8))
    else if start = 16#u8 then shortPrediction tail
    else if start = 104#u8 then
      match tail with
      | first :: second :: marker :: body =>
        if marker = 104#u8 then longPrediction first second body else .exact (.Err .InvalidStartByte)
      | _ => .exact (.Err .LengthShort)
    else .exact (.Err (if tail.length < 2 then .LengthShort else .InvalidStartByte))

theorem parse_correct (data : Slice U8) : parse data ⦃ (predict data.val).agrees ⦄ := by
  rcases wire : data.val with _ | ⟨start, tail⟩
  · exact empty_rejected data wire
  by_cases ack : start = 229#u8
  · subst start
    exact acknowledgement_prefix data tail wire
  by_cases short : start = 16#u8
  · subst start
    exact short_correct data tail wire
  by_cases long : start = 104#u8
  · subst start
    rcases tail with _ | ⟨first, _ | ⟨second, _ | ⟨marker, body⟩⟩⟩
    all_goals try solve | exact missingRepeatedStart_rejected data _ wire (by simp)
    by_cases repeated : marker = 104#u8
    · subst marker
      exact long_correct data first second body wire
    · simpa [predict, repeated, Prediction.agrees] using
        wrongRepeatedStart_rejected data first second marker body wire repeated
  · simpa only [predict, ite_eq_right ack, ite_eq_right short, ite_eq_right long, Prediction.agrees] using unknown_start data start tail wire ack short long

private theorem Prediction.unique (p : Prediction) (a b : core.result.Result WiredFrame m_bus_core.FrameError)
    (ha : p.agrees a) (hb : p.agrees b) : a = b := by
  cases p with
  | exact expected => exact ha.trans hb.symm
  | payload control function address bytes =>
    rcases a with frame | error <;> try contradiction
    rcases b with other | error <;> try contradiction
    cases frame <;> cases other <;> simp_all [Prediction.agrees, carries, Slice.eq_iff]

theorem parse_exact (data : Slice U8) : parse data ⦃ actual =>
    ∀ candidate, (predict data.val).agrees candidate ↔ candidate = actual ⦄ := by
  apply spec_mono (parse_correct data)
  intro actual matched candidate
  exact ⟨fun h => Prediction.unique _ _ _ h matched, fun h => h ▸ matched⟩

#print axioms parse_exact

def isLongOrControl : core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame ..) | .Ok (.ControlFrame ..) => True
  | _ => False

private theorem longPrediction_markers (first second : U8) (body : List U8) (outcome)
    (agrees : (longPrediction first second body).agrees outcome) (success : isLongOrControl outcome) :
    first = second ∧ body.length = first.val + 2 ∧ body.getLast? = some 22#u8 := by
  cases checked : specifiedOutcome body with
  | Err error =>
    have equal : outcome = .Err error := by simpa [longPrediction, checked, Prediction.agrees] using agrees
    simp [equal, isLongOrControl] at success
  | Ok state =>
    cases state
    by_cases wrong : first ≠ second ∨ body.length ≠ first.val + 2
    · have equal : outcome = .Err .WrongLengthIndication := by
        simpa only [longPrediction, checked, ite_eq_left wrong, Prediction.agrees] using agrees
      simp [equal, isLongOrControl] at success
    by_cases stop : body.getLast? = some 22#u8
    · push Not at wrong
      exact ⟨wrong.1, wrong.2, stop⟩
    · have equal : outcome = .Err .InvalidStopByte := by
        simpa only [longPrediction, checked, ite_eq_right wrong, ite_eq_left stop, Prediction.agrees] using agrees
      simp [equal, isLongOrControl] at success

theorem long_control_delimiters (data : Slice U8) :
    parse data ⦃ outcome => isLongOrControl outcome →
      ∃ length body, data.val = 104#u8 :: length :: length :: 104#u8 :: body ∧
        body.length = length.val + 2 ∧ data.val.getLast? = some 22#u8 ⦄ := by
  apply spec_mono (spec_and (longAndControlFrames_haveBothMarkers data) (parse_correct data))
  rintro outcome ⟨markers, prediction⟩ success
  have both : data.val[0]? = some 104#u8 ∧ data.val[3]? = some 104#u8 := by
    cases outcome with
    | Err error => simp [isLongOrControl] at success
    | Ok frame => cases frame <;> simp_all [markersValid, isLongOrControl]
  obtain ⟨first, second, body, wire⟩ :
      ∃ first second body, data.val = 104#u8 :: first :: second :: 104#u8 :: body := by
    rcases eq : data.val with _ | ⟨start, _ | ⟨first, _ | ⟨second, _ | ⟨marker, body⟩⟩⟩⟩
    all_goals simp_all
  have predicted : (longPrediction first second body).agrees outcome := by
    simpa [wire, predict] using prediction
  obtain ⟨rfl, size, stop⟩ := longPrediction_markers first second body outcome predicted success
  refine ⟨first, body, wire, size, ?_⟩
  rw [wire]
  change ([104#u8, first, first, 104#u8] ++ body).getLast? = _
  rw [List.getLast?_append, stop]
  rfl

private def isControl : core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.ControlFrame ..) => True
  | _ => False

private def isLong : core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame ..) => True
  | _ => False

def payloadBound : core.result.Result WiredFrame m_bus_core.FrameError → Prop
  | .Ok (.LongFrame _ _ payload) | .Ok (.ControlFrame _ _ payload) => payload.val.length ≤ 253
  | _ => True

private theorem fields_payload_bound (content : List U8) (received : U8) (size : content.length ≤ 255)
    (result : core.result.Result WiredFrame m_bus_core.FrameError) (decoded : (fields content received).agrees result) :
    payloadBound result := by
  cases conversion : supportedFunction (content.headD received) with
  | Err error =>
    change (fields content received).agrees result at decoded
    simp only [fields, conversion, Prediction.agrees] at decoded
    simp [decoded, payloadBound]
  | Ok fn =>
    simp only [fields, conversion] at decoded
    rcases content with _ | ⟨control, _ | ⟨address, payload⟩⟩
    all_goals cases result with
    | Err _ => trivial
    | Ok frame => cases frame <;> simp_all [Prediction.agrees, carries, payloadBound] <;> omega

theorem payload_bound (data : Slice U8) : parse data ⦃ payloadBound ⦄ := by
  apply spec_mono (spec_and (long_control_delimiters data) (parse_correct data))
  rintro outcome ⟨delimiters, decoded⟩
  by_cases long : isLongOrControl outcome
  · obtain ⟨length, body, wire, size, lastByte⟩ := delimiters long
    have last : body.getLast? = some 22#u8 := by
      cases body <;> simp_all
    have capacity : length.val < 256 := by scalar_tac
    simp only [wire, predict] at decoded
    change (longPrediction length length body).agrees outcome at decoded
    cases checked : specifiedOutcome body with
    | Err error =>
      have same : outcome = .Err error := by simpa [longPrediction, checked, Prediction.agrees] using decoded
      simp [same, payloadBound]
    | Ok checkedUnit =>
      cases checkedUnit
      refine fields_payload_bound body.dropLast.dropLast (body.dropLast.getLastD 0#u8) ?_ outcome ?_
      · simp only [List.length_dropLast, size]
        omega
      · simpa [longPrediction, checked, size, last] using decoded
  · cases outcome with
    | Err _ => trivial
    | Ok frame => cases frame <;> simp_all [isLongOrControl, payloadBound]

#print axioms payload_bound

private def publishedControl : List U8 := [0x68#u8, 0x03#u8, 0x03#u8, 0x68#u8, 0x53#u8, 0xFE#u8, 0xBD#u8, 0x0E#u8, 0x16#u8]
private def simpleLong : List U8 := [0x68#u8, 0x04#u8, 0x04#u8, 0x68#u8, 0x08#u8, 0x01#u8, 0x78#u8, 0x00#u8, 0x81#u8, 0x16#u8]

theorem control_nonvacuous : parse (Slice.from publishedControl (by simp [publishedControl]; scalar_tac)) ⦃ isControl ⦄ := by
  apply spec_mono (parse_correct _)
  intro outcome predicted
  have agreesShape : (Prediction.payload 0x53#u8 (.SndUd false) (wireAddress 0xFE#u8) [0xBD#u8]).agrees outcome := by
    exact predicted
  cases outcome with
  | Err error => contradiction
  | Ok frame => cases frame <;> simp_all [Prediction.agrees, carries, isControl]

theorem long_nonvacuous : parse (Slice.from simpleLong (by simp [simpleLong]; scalar_tac)) ⦃ isLong ⦄ := by
  apply spec_mono (parse_correct _)
  intro outcome predicted
  have agreesShape : (Prediction.payload 0x08#u8 (.RspUd false false) (wireAddress 0x01#u8) [0x78#u8, 0x00#u8]).agrees outcome := by
    exact predicted
  cases outcome with
  | Err error => contradiction
  | Ok frame => cases frame <;> simp_all [Prediction.agrees, carries, isLong]

#print axioms long_control_delimiters
#print axioms control_nonvacuous
#print axioms long_nonvacuous

end WiredFrames
