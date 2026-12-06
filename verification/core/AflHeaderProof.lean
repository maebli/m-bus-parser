import ApplicationEntry
import AflControlsProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.authentication

namespace AflHeaderProof

structure HeaderFields where
  messageControl : U8
  keyInformation : Option U16
  messageCounter : U32
  messageLength : Option U16
  mac : List U8
  transport : List U8

def fields : core.result.Result AuthenticationHeader ApplicationLayerError →
    core.result.Result HeaderFields ApplicationLayerError
  | .Err error => .Err error
  | .Ok h => .Ok ⟨h.message_control, h.key_information, h.message_counter,
      h.message_length, h.mac.val, h.transport.val⟩

@[simp] private theorem fields_error (error : ApplicationLayerError) :
    fields (.Err error) = .Err error := rfl

private def word (lo hi : U8) : U16 :=
  ⟨BitVec.fromLEBytes [lo.bv, hi.bv]⟩

private def counter (b0 b1 b2 b3 : U8) : U32 :=
  ⟨BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]⟩

private def transportCheck (transport : List U8) : core.result.Result Unit ApplicationLayerError :=
  match transport with
  | [] => .Err (.InvalidPayload (toStr "AFL transport header"))
  | ci :: _ =>
    if 140 ≤ ci.val ∧ ci.val ≤ 144 then
      .Err (.InvalidPayload (toStr "AFL transport header"))
    else .Ok ()

private def messageLengthCheck (hasLength : Bool) (trailer : List U8) (transportLength : Nat) :
    core.result.Result (Option U16) ApplicationLayerError :=
  if hasLength then
    match trailer with
    | [lo, hi] =>
      let length := word lo hi
      if length.val = transportLength ∧ length.val ≤ 16384 then .Ok (some length)
      else .Err (.InvalidPayload (toStr "AFL message length"))
    | _ => .Err (.InvalidPayload (toStr "AFL message length"))
  else
    match trailer with
    | [] => .Ok none
    | _ => .Err (.InvalidPayload (toStr "AFL length"))

private def expectedMessageLength (control : U8) (key : Option U16) (count : U32)
    (hasLength : Bool) (mac trailer transport : List U8) :
    core.result.Result HeaderFields ApplicationLayerError :=
  match messageLengthCheck hasLength trailer transport.length with
  | .Err error => .Err error
  | .Ok length =>
    match transportCheck transport with
    | .Err error => .Err error
    | .Ok _ => .Ok ⟨control, key, count, length, mac, transport⟩

private def expectedCounter (control : U8) (key : Option U16) (hasLength : Bool)
    (body transport : List U8) : core.result.Result HeaderFields ApplicationLayerError :=
  match body with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match AflControlsProof.expectedMacLength (control.val % 16) with
    | .Err error => .Err error
    | .Ok size =>
      if rest.length < size.val then .Err .InsufficientData
      else expectedMessageLength control key (counter b0 b1 b2 b3) hasLength
        (rest.take size.val) (rest.drop size.val) transport
  | _ => .Err .InsufficientData

private def expectedControls (header transport : List U8) :
    core.result.Result HeaderFields ApplicationLayerError :=
  match header with
  | low :: high :: control :: body =>
    match AflControlsProof.expected low.bv high.bv control.bv with
    | .Err error => .Err error
    | .Ok flags =>
      if flags.has_key_information then
        match body with
        | lo :: hi :: rest => expectedCounter control (some (word lo hi))
            flags.has_message_length rest transport
        | _ => .Err .InsufficientData
      else expectedCounter control none flags.has_message_length body transport
  | _ => .Err .InsufficientData

def expected (wire : List U8) : core.result.Result HeaderFields ApplicationLayerError :=
  match wire with
  | ci :: length :: rest =>
    if ci != 144#u8 then .Err (.InvalidPayload (toStr "AFL header"))
    else if rest.length < length.val then .Err .InsufficientData
    else expectedControls (rest.take length.val) (rest.drop length.val)
  | _ => .Err (.InvalidPayload (toStr "AFL header"))

private theorem exact_result {α : Type} (computation : Result α) (value : α)
    (spec : computation ⦃ result => result = value ⦄) : computation = ok value := by
  cases computation using Result.cases <;> simp_all

private theorem headerLength (length : U8) : (UScalar.cast .Usize length).val = length.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  exact Nat.le_trans (by decide : 8 ≤ 32) System.Platform.le_numBits

private theorem controls (low high control : U8) :
    AuthenticationControls.parse low high control =
      ok (AflControlsProof.expected low.bv high.bv control.bv) :=
  exact_result _ _ (AflControlsProof.parse_correct low high control)

private theorem macLength (control : U8) :
    AuthenticationControls.mac_length control = ok (AflControlsProof.expectedMacLength (control.val % 16)) :=
  exact_result _ _ (AflControlsProof.mac_length_correct control)

private theorem transport_correct (transport : Slice U8) :
    AuthenticationHeader.validate_transport transport = ok (transportCheck transport.val) := by
  rcases wire : transport.val with _ | ⟨ci, rest⟩
  all_goals simp [AuthenticationHeader.validate_transport, transportCheck, wire,
    Slice.index_usize, UScalar.le_equiv]
  split <;> simp_all
  split <;> simp_all

private theorem word_ok (lo hi : U8) :
    core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi]) = word lo hi := rfl

private theorem counter_ok (a b c d : U8) :
    core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]) = counter a b c d := rfl

private theorem length_correct (hasLength : Bool) (trailer : Slice U8) (transportLength : Usize) :
    AuthenticationHeader.parse_message_length hasLength trailer transportLength =
      ok (messageLengthCheck hasLength trailer.val transportLength.val) := by
  cases hasLength
  all_goals rcases wire : trailer.val with _ | ⟨lo, _ | ⟨hi, _ | ⟨extra, rest⟩⟩⟩
  all_goals simp [AuthenticationHeader.parse_message_length, messageLengthCheck, wire, Slice.index_usize,
    UScalar.eq_equiv, UScalar.lt_equiv, lift, word_ok,
    core.convert.num.FromUsizeU16.from_val_eq]
  split <;> simp_all
  split <;> simp_all

private theorem body_correct (control : U8) (key : Option U16) (hasLength : Bool)
    (body transport : Slice U8) : AuthenticationHeader.parse_body control key hasLength body transport
      ⦃ result => fields result = expectedCounter control key hasLength body.val transport.val ⦄ := by
  rcases wire : body.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals simp [AuthenticationHeader.parse_body, expectedCounter, wire, Slice.index_usize,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, lift, counter_ok, macLength]
  have four : ¬rest.length + 1 + 1 + 1 + 1 < 4 := by omega
  simp only [four, ↓reduceIte]
  cases AflControlsProof.expectedMacLength (control.val % 16) with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok size =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    by_cases enough : rest.length < size.val
    · simp [enough]
    · simp only [enough, ↓reduceIte]
      have bound : size ≤ (body.drop 4#usize).length := by
        simpa [wire] using Nat.le_of_not_lt enough
      apply spec_bind (core.slice.Slice.split_at.spec _ size bound)
      rintro ⟨mac, trailer⟩ ⟨_, _, macBytes, trailerBytes⟩
      simp [wire] at macBytes trailerBytes
      simp [length_correct, trailerBytes, expectedMessageLength]
      cases messageLengthCheck hasLength (rest.drop size.val) transport.val.length with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok length =>
        simp [transport_correct]
        cases transportCheck transport.val with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok accepted =>
          simp [fields, macBytes]

private theorem header_correct (header transport : Slice U8) :
    AuthenticationHeader.parse_header header transport ⦃ result =>
      fields result = expectedControls header.val transport.val ⦄ := by
  rcases wire : header.val with _ | ⟨low, _ | ⟨high, _ | ⟨control, rest⟩⟩⟩
  all_goals simp [AuthenticationHeader.parse_header, expectedControls, wire, Slice.index_usize,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, controls]
  have three : ¬rest.length + 1 + 1 + 1 < 3 := by omega
  simp only [three, ↓reduceIte]
  cases AflControlsProof.expected low.bv high.bv control.bv with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok flags =>
    cases present : flags.has_key_information
    · simpa [core.result.Result.Insts.CoreOpsTry.branch, present, wire] using
        body_correct control none flags.has_message_length (header.drop 3#usize) transport
    · rcases rest with _ | ⟨lo, _ | ⟨hi, rest⟩⟩
      all_goals simp [core.result.Result.Insts.CoreOpsTry.branch, present, lift, word_ok]
      simpa [wire] using
        body_correct control (some (word lo hi)) flags.has_message_length
          ((header.drop 3#usize).drop 2#usize) transport

theorem parse_correct (data : Slice U8) : AuthenticationHeader.parse data ⦃ result =>
    fields result = expected data.val ⦄ := by
  rcases wire : data.val with _ | ⟨ci, _ | ⟨length, rest⟩⟩
  all_goals simp [AuthenticationHeader.parse, wire, expected, Slice.index_usize,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, lift]
  split
  · by_cases enough : rest.length < length.val
    · simp [enough]
    · simp only [enough, ↓reduceIte]
      have bound : UScalar.cast .Usize length ≤ (data.drop 2#usize).length := by
        simpa [wire, headerLength] using Nat.le_of_not_lt enough
      apply spec_bind (core.slice.Slice.split_at.spec _ _ bound)
      rintro ⟨header, transport⟩ ⟨_, _, headerBytes, transportBytes⟩
      simp [wire] at headerBytes transportBytes
      simpa [headerBytes, transportBytes] using header_correct header transport
  · simp_all

theorem parse_error (data : Slice U8) (error : ApplicationLayerError)
    (decoded : expected data.val = .Err error) :
    AuthenticationHeader.parse data = ok (.Err error) := by
  apply exact_result
  apply spec_mono (parse_correct data)
  intro result parsed
  rw [decoded] at parsed
  cases result <;> simp [fields] at parsed ⊢
  assumption

def requireNoMessageLength {α : Type} (lengthOf : α → Option U16)
    (parsed : core.result.Result α ApplicationLayerError) : core.result.Result α ApplicationLayerError :=
  match parsed with
  | .Err error => .Err error
  | .Ok header =>
    match lengthOf header with
    | none => .Ok header
    | some _ => .Err (.InvalidPayload (toStr "AFL message length"))

theorem parse_strict_relation (data : Slice U8) :
    AuthenticationHeader.parse_strict data =
      Std.bind (AuthenticationHeader.parse data)
        (fun parsed => ok (requireNoMessageLength AuthenticationHeader.message_length parsed)) := by
  unfold AuthenticationHeader.parse_strict
  congr 1
  funext result
  cases result with
  | Err error =>
    simp [requireNoMessageLength, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok header =>
    cases present : header.message_length <;>
      simp [requireNoMessageLength, core.result.Result.Insts.CoreOpsTry.branch,
        core.option.Option.is_some, present]

theorem parse_strict_preserves_no_message_length (data : Slice U8) (header : AuthenticationHeader)
    (compatible : AuthenticationHeader.parse data = ok (.Ok header))
    (absent : header.message_length = none) :
    AuthenticationHeader.parse_strict data = ok (.Ok header) := by
  simp [parse_strict_relation, compatible, requireNoMessageLength, absent]

theorem parse_strict_preserves_errors (data : Slice U8) (error : ApplicationLayerError)
    (compatible : AuthenticationHeader.parse data = ok (.Err error)) :
    AuthenticationHeader.parse_strict data = ok (.Err error) := by
  simp [parse_strict_relation, compatible, requireNoMessageLength]

private theorem fields_require_no_message_length
    (parsed : core.result.Result AuthenticationHeader ApplicationLayerError) :
    fields (requireNoMessageLength AuthenticationHeader.message_length parsed) =
      requireNoMessageLength HeaderFields.messageLength (fields parsed) := by
  cases parsed with
  | Err error => rfl
  | Ok header =>
    cases present : header.message_length <;>
      simp [requireNoMessageLength, fields, present]

theorem parse_strict_correct (data : Slice U8) : AuthenticationHeader.parse_strict data ⦃ result =>
    fields result = requireNoMessageLength HeaderFields.messageLength (expected data.val) ⦄ := by
  rw [parse_strict_relation]
  apply spec_bind (parse_correct data)
  intro parsed agrees
  simp only [spec_ok, fields_require_no_message_length, agrees]

theorem parse_strict_error (data : Slice U8) (error : ApplicationLayerError)
    (decoded : requireNoMessageLength HeaderFields.messageLength (expected data.val) = .Err error) :
    AuthenticationHeader.parse_strict data = ok (.Err error) := by
  apply exact_result
  apply spec_mono (parse_strict_correct data)
  intro result parsed
  rw [decoded] at parsed
  cases result <;> simp [fields] at parsed ⊢
  assumption

private theorem controls_transport_check (headerBytes transport : List U8) (header : HeaderFields)
    (parsed : expectedControls headerBytes transport = .Ok header) :
    transportCheck header.transport = .Ok () := by
  simp only [expectedControls, expectedCounter, expectedMessageLength] at parsed
  repeat' first | contradiction | (solve | cases parsed; assumption) | split at parsed

theorem accepted_transport_control (wire : List U8) (header : HeaderFields)
    (accepted : expected wire = .Ok header) :
    ∃ byte, header.transport.head? = some byte ∧ ¬ (140 ≤ byte.val ∧ byte.val ≤ 144) := by
  have checked : transportCheck header.transport = .Ok () := by
    rcases wire with _ | ⟨ci, _ | ⟨length, rest⟩⟩ <;> simp only [expected] at accepted
    all_goals try contradiction
    split at accepted <;> try contradiction
    split at accepted <;> try contradiction
    exact controls_transport_check _ _ _ accepted
  cases transport : header.transport with
  | nil => simp [transportCheck, transport] at checked
  | cons byte tail =>
    refine ⟨byte, rfl, ?_⟩
    simpa [transportCheck, transport] using checked

private theorem controls_transport (headerBytes transport : List U8) (header : HeaderFields)
    (parsed : expectedControls headerBytes transport = .Ok header) : header.transport = transport := by
  simp only [expectedControls, expectedCounter, expectedMessageLength] at parsed
  repeat' first | contradiction | (solve | cases parsed; rfl) | split at parsed

theorem accepted_transport_suffix (ci length : U8) (rest : List U8) (header : HeaderFields)
    (accepted : expected (ci :: length :: rest) = .Ok header) :
    header.transport = rest.drop length.val := by
  simp only [expected] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  exact controls_transport _ _ _ accepted

theorem transport_shorter (wire : List U8) (header : HeaderFields)
    (accepted : expected wire = .Ok header) : header.transport.length < wire.length := by
  rcases wire with _ | ⟨ci, _ | ⟨length, rest⟩⟩ <;> simp only [expected] at accepted
  all_goals try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  rw [controls_transport _ _ _ accepted, List.length_drop]
  simp
  omega

def mode7LengthFixture : List U8 := [
    144#u8, 17#u8, 0#u8, 60#u8, 101#u8, 179#u8, 10#u8, 0#u8, 0#u8, 185#u8, 230#u8, 5#u8,
    117#u8, 21#u8, 101#u8, 41#u8, 56#u8, 22#u8, 0#u8, 122#u8, 117#u8, 0#u8, 16#u8, 7#u8,
    16#u8, 211#u8, 113#u8, 200#u8, 1#u8, 212#u8, 9#u8, 176#u8, 217#u8, 40#u8, 213#u8, 101#u8,
    151#u8, 89#u8, 194#u8, 236#u8, 147#u8]

theorem mode7_length_fixture_compatibility :
    (match expected mode7LengthFixture with
      | .Ok header => header.messageLength
      | .Err _ => none) = some 22#u16 := by rfl

theorem mode7_length_fixture_strict (data : Slice U8) (wire : data.val = mode7LengthFixture) :
    AuthenticationHeader.parse_strict data ⦃ result =>
      result = .Err (.InvalidPayload (toStr "AFL message length")) ⦄ := by
  apply spec_mono (parse_strict_correct data)
  intro result parsed
  rw [wire] at parsed
  have rejection : requireNoMessageLength HeaderFields.messageLength (expected mode7LengthFixture) =
      .Err (.InvalidPayload (toStr "AFL message length")) := by rfl
  rw [rejection] at parsed
  cases result <;> simp [fields] at parsed ⊢
  assumption

#print axioms parse_error
#print axioms parse_correct
#print axioms parse_strict_relation
#print axioms parse_strict_correct
#print axioms parse_strict_error
#print axioms parse_strict_preserves_no_message_length
#print axioms parse_strict_preserves_errors
#print axioms mode7_length_fixture_compatibility
#print axioms mode7_length_fixture_strict

theorem parser_transport_shorter (data : Slice U8) (strict : Bool) :
    (if strict then AuthenticationHeader.parse_strict data else AuthenticationHeader.parse data)
      ⦃ fun result => match result with
        | .Ok header => header.transport.val.length < data.val.length
        | .Err _ => True ⦄ := by
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · apply spec_mono (parse_correct data)
    intro result agrees
    cases result with
    | Err error => trivial
    | Ok header => exact transport_shorter _ _ agrees.symm
  · rw [parse_strict_relation]
    apply spec_bind (parse_correct data)
    intro result agrees
    cases result with
    | Err error => exact (spec_ok _).2 trivial
    | Ok header =>
      cases present : header.message_length <;>
        simp [requireNoMessageLength, present, spec_ok]
      exact transport_shorter _ _ agrees.symm

#print axioms parser_transport_shorter

private theorem length_option_present (trailer : List U8) (total : Nat) (len : Option U16)
    (parsed : messageLengthCheck true trailer total = .Ok len) : len.isSome = true := by
  simp only [messageLengthCheck, ↓reduceIte] at parsed
  repeat' first | contradiction | (solve | cases parsed; rfl) | split at parsed

private theorem counter_length_flag (control : U8) (key : Option U16) (body transport : List U8)
    (header : HeaderFields) (parsed : expectedCounter control key true body transport = .Ok header) :
    header.messageLength.isSome = true := by
  simp only [expectedCounter, expectedMessageLength] at parsed
  repeat' first | contradiction | (solve | cases parsed; exact length_option_present _ _ _ (by assumption)) | split at parsed

private theorem decoded_length_flag (low high control : U8) (flags : AuthenticationControls)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true)
    (valid : AflControlsProof.expected low.bv high.bv control.bv = .Ok flags) :
    flags.has_message_length = true := by
  unfold AflControlsProof.expected at valid
  split at valid <;> try contradiction
  split at valid <;> try contradiction
  cases valid
  cases h : high.bv.getLsbD 4 <;> simp_all

private theorem controls_length_flag (low high control : U8) (body transport : List U8)
    (header : HeaderFields) (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true)
    (parsed : expectedControls (low :: high :: control :: body) transport = .Ok header) :
    header.messageLength.isSome = true := by
  simp only [expectedControls] at parsed
  split at parsed
  · contradiction
  · rename_i flags valid
    rw [decoded_length_flag _ _ _ _ flag valid] at parsed
    repeat' first | contradiction | (solve | exact counter_length_flag _ _ _ _ _ parsed) | split at parsed

theorem wire_length_flag_rejected (size low high control : U8) (tail : List U8)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, requireNoMessageLength HeaderFields.messageLength
      (expected (0x90#u8 :: size :: low :: high :: control :: tail)) = .Err error := by
  simp [expected]
  split
  · exact ⟨_, rfl⟩
  · generalize size.val = n
    rcases n with _ | _ | _ | n
    all_goals try exact ⟨_, rfl⟩
    simp only [List.take_succ_cons]
    generalize eq : expectedControls _ _ = parsed
    cases parsed with
    | Err error => exact ⟨_, rfl⟩
    | Ok header =>
      have present := controls_length_flag _ _ _ _ _ _ flag eq
      cases h : header.messageLength <;> simp_all [requireNoMessageLength]

#print axioms wire_length_flag_rejected

end AflHeaderProof
