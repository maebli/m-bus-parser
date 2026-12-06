import ApplicationEntry
import AflApplicationProof
import ExtendedLinkProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.m_bus_core

namespace ApplicationEntry

set_option maxHeartbeats 3000000

noncomputable def parse (data : Slice U8) : Result (core.result.Result UserDataBlock ApplicationLayerError) :=
  UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from data

def knownControl (byte : U8) : Prop :=
  let value := byte.val
  value ∈ [0x50, 0x51, 0x52, 0x54, 0x5A, 0x5B, 0x5C, 0x60, 0x61, 0x64, 0x65, 0x89,
           0xB1, 0xB2, 0xB3, 0xB4, 0xB6] ∨
    (0x69 ≤ value ∧ value ≤ 0x85) ∨ (0x8A ≤ value ∧ value ≤ 0x8E) ∨
    (0x90 ≤ value ∧ value ≤ 0x97) ∨ (0xA0 ≤ value ∧ value ≤ 0xAF) ∨
    (0xB8 ≤ value ∧ value ≤ 0xBF)

set_option maxHeartbeats 2000000 in
private theorem invalidControl (byte : U8) (unknown : ¬ knownControl byte) :
    byte ≠ 0x90#u8 ∧ ControlInformation.from byte = ok (.Err (.InvalidControlInformation byte)) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> first | (exact ⟨by decide, rfl⟩) | (exact (unknown (by unfold knownControl; decide)).elim)

def resetMeaning (byte : U8) : ApplicationResetSubcode :=
  match byte.val / 16 with
  | 0 => .All byte
  | 1 => .UserData byte
  | 2 => .SimpleBilling byte
  | 3 => .EnhancedBilling byte
  | 4 => .MultiTariffBilling byte
  | 5 => .InstantaneousValues byte
  | 6 => .LoadManagementValues byte
  | 7 => .Reserved1 byte
  | 8 => .InstallationStartup byte
  | 9 => .Testing byte
  | 10 => .Calibration byte
  | 11 => .ConfigurationUpdates byte
  | 12 => .Manufacturing byte
  | 13 => .Development byte
  | 14 => .Selftest byte
  | _ => .Reserved2 byte

private theorem resetMeaning_correct (byte : U8) :
    ApplicationResetSubcode.from byte = ok (resetMeaning byte) := by
  have nonnegative : 0 ≤ (4#i32).val := by decide
  have shiftFits : 4 < UScalarTy.U8.numBits := by decide
  have shift : (4#i32).toNat = 4 := by decide
  simp only [ApplicationResetSubcode.from, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    nonnegative, UScalar.shiftRight, shift, shiftFits, ite_true, bind_ok, resetMeaning]
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> rfl


private theorem resetControl :
    ControlInformation.from 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl

private theorem selectControl : ControlInformation.from 0x52#u8 = ok (.Ok .SelectSlave) := rfl

private theorem sendControl : ControlInformation.from 0x51#u8 = ok (.Ok .SendData) := rfl

private theorem noTransportControl :
    ControlInformation.from 0x78#u8 = ok (.Ok .ApplicationLayerNoTransport) := rfl

theorem empty_correct (data : Slice U8) (empty : data.val = []) :
    parse data = ok (.Err .MissingControlInformation) := by
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  simp [core.slice.Slice.is_empty, empty]

theorem invalid_control_mode (data : Slice U8) (byte : U8) (tail : List U8) (strict : Bool)
    (wire : data.val = byte :: tail) (unknown : ¬ knownControl byte) :
    UserDataBlock.parse data strict = ok (.Err (.InvalidControlInformation byte)) := by
  have invalid := invalidControl byte unknown
  unfold UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    invalid.1, invalid.2, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem invalid_control_correct (data : Slice U8) (byte : U8) (tail : List U8)
    (wire : data.val = byte :: tail) (unknown : ¬ knownControl byte) :
    parse data = ok (.Err (.InvalidControlInformation byte)) :=
  invalid_control_mode data byte tail false wire unknown

theorem reset_short_correct (data : Slice U8) (wire : data.val = [0x50#u8]) :
    parse data = ok (.Err .InsufficientData) := by
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, core.slice.Slice.get,
      wire,
    resetControl, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem reset_correct (data : Slice U8) (subcode : U8) (tail : List U8)
    (wire : data.val = 0x50#u8 :: subcode :: tail) :
    parse data = ok (.Ok (.ResetAtApplicationLevel (resetMeaning subcode))) := by
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, core.slice.Slice.get,
      wire,
    resetControl, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    resetMeaning_correct]

theorem select_length_error (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x52#u8 :: tail) (length : data.val.length ≠ 9) :
    parse data = ok (.Err (.InvalidDataLength 9#usize (Slice.len data))) := by
  have wrongLength : Slice.len data ≠ 9#usize := by
    intro same
    exact length (congrArg UScalar.val same)
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire,
    selectControl, core.result.Result.Insts.CoreOpsTry.branch, wrongLength]

theorem select_correct (data : Slice U8) (id0 id1 id2 id3 manufacturer0 manufacturer1 version deviceType : U8)
    (bytes : data.val = [0x52#u8, id0, id1, id2, id3, manufacturer0, manufacturer1, version, deviceType]) :
    parse data = ok (.Ok (.SelectSlave ⟨Array.make 4#usize [id0, id1, id2, id3],
      Array.make 2#usize [manufacturer0, manufacturer1], version, deviceType⟩)) := by
  have length : Slice.len data = 9#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, bytes]
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, bytes,
    selectControl, core.result.Result.Insts.CoreOpsTry.branch, length]

private theorem no_transport_mode (data : Slice U8) (byte : U8) (tail : List U8) (strict : Bool)
    (wire : data.val = byte :: tail) (control : byte = 0x51#u8 ∨ byte = 0x78#u8) :
    UserDataBlock.parse data strict ⦃ fun outcome => ∃ payload : Slice U8, payload.val = tail ∧
      outcome = .Ok (.VariableDataStructureWithoutTplHeader none payload) ⦄ := by
  unfold UserDataBlock.parse
  rcases control with rfl | rfl <;>
    simp [core.slice.Slice.is_empty, Slice.index_usize, core.slice.Slice.get,
      wire,
      sendControl, noTransportControl, core.result.Result.Insts.CoreOpsTry.branch,
      core.slice.index.SliceIndexRangeUsizeSlice.get,
      core.option.Option.ok_or, Slice.len, List.slice, spec_ok]

theorem no_transport_correct (data : Slice U8) (byte : U8) (tail : List U8)
    (wire : data.val = byte :: tail) (control : byte = 0x51#u8 ∨ byte = 0x78#u8) :
    parse data ⦃ fun outcome => ∃ payload : Slice U8, payload.val = tail ∧
      outcome = .Ok (.VariableDataStructureWithoutTplHeader none payload) ⦄ :=
  no_transport_mode data byte tail false wire control

def ellNestedCi (third : Bool) : U8 := if third then 0x8E#u8 else 0x8C#u8

def ellNestedFormat (third : Bool) : extended_link_layer.EllFormat :=
  if third then .FormatIII else .FormatI

private def ellNestedControl (third : Bool) : ControlInformation :=
  if third then .ExtendedLinkLayerIII else .ExtendedLinkLayerI

theorem ell_nested_dispatch (data : Slice U8) (third strict : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes) :
    UserDataBlock.parse data strict = parse_extended_nested (ellNestedControl third) data strict := by
  have control : ControlInformation.from (ellNestedCi third) = ok (.Ok (ellNestedControl third)) := by
    cases third <;> rfl
  cases third
  all_goals
    simp [ellNestedCi, ellNestedControl] at wire control ⊢
    unfold UserDataBlock.parse
    simp [core.slice.Slice.is_empty, Slice.index_usize, wire, control,
      core.result.Result.Insts.CoreOpsTry.branch]

private theorem exactResult {α : Type} (computation : Result α) (value : α)
    (checked : computation ⦃ result => result = value ⦄) : computation = ok value := by
  cases computation using Result.cases <;> simp_all

private theorem ell_nested_header_short (data : Slice U8) (third strict : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (short : bytes.length < if third then 10 else 2) :
    UserDataBlock.parse data strict = ok (.Err .InsufficientData) := by
  rw [ell_nested_dispatch data third strict bytes wire]
  have decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Err .InsufficientData := by
    cases third <;> simp only [ellNestedFormat, Bool.false_eq_true, ↓reduceIte, ExtendedLinkProof.expected]
    all_goals split <;> simp_all
    omega
  have hasCi : 1 ≤ data.val.length := by simp [wire]
  have valid := ExtendedLinkProof.parse_exact (data.drop 1#usize) (ellNestedFormat third)
  rw [show (data.drop 1#usize).val = bytes by simp [wire], decoded] at valid
  unfold parse_extended_nested
  cases third <;>
    simp [ellNestedControl, ellNestedFormat] at valid ⊢
  all_goals simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, hasCi,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, valid]

theorem ell_strict_header_truncated (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (short : data.val.length < if third then 11 else 3) :
    parse_application_layer_strict_afl data = ok (.Err .InsufficientData) := by
  apply ell_nested_header_short data third true bytes wire
  cases third <;> simp_all <;> omega

theorem ell_compatible_header_truncated (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (short : data.val.length < if third then 11 else 3) :
    parse data = ok (.Err .InsufficientData) := by
  apply ell_nested_header_short data third false bytes wire
  cases third <;> simp_all <;> omega

private theorem ell_nested_empty_application (data : Slice U8) (third strict : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (length : data.val.length = if third then 11 else 3) :
    UserDataBlock.parse data strict = ok (.Err .MissingControlInformation) := by
  rw [ell_nested_dispatch data third strict bytes wire]
  have fullHeader : ∃ ell count, ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, count) := by
    cases third with
    | false =>
      rcases bytes with _ | ⟨cc, _ | ⟨access, rest⟩⟩ <;>
        simp_all [ellNestedCi, ellNestedFormat, ExtendedLinkProof.expected]
    | true =>
      rcases bytes with _ | ⟨cc, _ | ⟨access, _ | ⟨low, _ | ⟨high, _ |
        ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp_all [ellNestedCi, ellNestedFormat, ExtendedLinkProof.expected]
  obtain ⟨ell, consumed, decoded⟩ := fullHeader
  have empty : bytes.drop consumed.val = [] := by
    have size := ExtendedLinkProof.nested_payload_length bytes (ellNestedCi third) third ell consumed decoded
    cases third <;> simp at length size ⊢ <;> rw [wire] at length <;> simp at length <;> omega
  let ellBytes := data.drop 1#usize
  have ellWire : ellBytes.val = bytes := by simp [ellBytes, wire]
  have valid := ExtendedLinkProof.parse_exact ellBytes (ellNestedFormat third)
  rw [ellWire, decoded] at valid
  have enough : consumed.val ≤ bytes.length :=
    ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
  have offsetBounds : 1 + consumed.val ≤ data.length := by simp [wire]; omega
  have noOverflow : (1#usize).val + consumed.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact offsetBounds.trans (Slice.length_ineq data)
  apply exactResult
  unfold parse_extended_nested
  cases third
  all_goals
    simp [ellNestedFormat] at valid
    simp only [ellNestedControl, Bool.false_eq_true, ↓reduceIte]
    have hasCi : 1 ≤ data.val.length := by simp [wire]
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, hasCi,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      ← show ellBytes = data.drop 1#usize from rfl, valid]
    apply spec_bind (UScalar.add_spec (x := 1#usize) (y := consumed) noOverflow)
    intro offset offsetEq
    have existsPayload : offset.val ≤ data.length := by simpa [offsetEq] using offsetBounds
    have nestedBytes : (data.drop offset).val = [] := by simp [wire, offsetEq, empty]
    have nested : parse_ell_application (data.drop offset) strict = ok (.Err .MissingControlInformation) := by
      unfold parse_ell_application UserDataBlock.parse
      simp [core.slice.Slice.is_empty, nestedBytes]
    cases strict <;> simp [existsPayload, nested]

theorem ell_strict_missing_application (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (length : data.val.length = if third then 11 else 3) :
    parse_application_layer_strict_afl data = ok (.Err .MissingControlInformation) :=
  ell_nested_empty_application data third true bytes wire length

theorem ell_compatible_missing_application (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (length : data.val.length = if third then 11 else 3) :
    parse data = ok (.Err .MissingControlInformation) :=
  ell_nested_empty_application data third false bytes wire length

private theorem ell_nested_error (data : Slice U8) (third strict : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (ell : extended_link_layer.ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, consumed))
    (error : ApplicationLayerError)
    (nested : ∀ payload : Slice U8, payload.val = bytes.drop consumed.val →
      parse_ell_application payload strict = ok (.Err error))
    (strictError : strict = true → error = .MissingControlInformation ∨
      error = .InvalidPayload (toStr "AFL message length"))
    (compare : strict = true → error = .InvalidPayload (toStr "AFL message length") →
      Str.Insts.CoreCmpPartialEqStr.eq (toStr "AFL message length")
        (toStr "AFL message length") = ok true) :
    parse_extended_nested (ellNestedControl third) data strict =
      ok (.Err (if strict then error else .MissingControlInformation)) := by
  let ellBytes := data.drop 1#usize
  have ellWire : ellBytes.val = bytes := by simp [ellBytes, wire]
  have valid := ExtendedLinkProof.parse_exact ellBytes (ellNestedFormat third)
  rw [ellWire, decoded] at valid
  have enough : consumed.val ≤ bytes.length :=
    ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
  have offsetBounds : 1 + consumed.val ≤ data.length := by
    simp [wire]; omega
  have noOverflow : (1#usize).val + consumed.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact offsetBounds.trans (Slice.length_ineq data)
  apply exactResult
  unfold parse_extended_nested
  cases third
  all_goals
    simp [ellNestedFormat] at valid
    simp only [ellNestedControl, Bool.false_eq_true, ↓reduceIte]
    have hasCi : 1 ≤ data.val.length := by simp [wire]
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, hasCi,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← show ellBytes = data.drop 1#usize from rfl,
      valid]
    apply spec_bind (UScalar.add_spec (x := 1#usize) (y := consumed) noOverflow)
    intro offset offsetEq
    have existsPayload : offset.val ≤ data.length := by simpa [offsetEq] using offsetBounds
    have nestedBytes : (data.drop offset).val = bytes.drop consumed.val := by
      simp [wire, offsetEq]
    have parsed := nested (data.drop offset) nestedBytes
    cases strict
    · simp [existsPayload, parsed]
    · rcases strictError rfl with missing | lengthError
      · simp [existsPayload, parsed, missing]
      · simp [existsPayload, parsed, lengthError, compare rfl lengthError]

theorem ell_strict_propagates_afl_length (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (ell : extended_link_layer.ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, consumed))
    (nested : ∀ payload : Slice U8, payload.val = bytes.drop consumed.val →
      parse_ell_application payload true = ok (.Err (.InvalidPayload (toStr "AFL message length"))))
    (compare : Str.Insts.CoreCmpPartialEqStr.eq (toStr "AFL message length")
      (toStr "AFL message length") = ok true) :
    parse_application_layer_strict_afl data = ok (.Err (.InvalidPayload (toStr "AFL message length"))) := by
  unfold parse_application_layer_strict_afl
  rw [ell_nested_dispatch data third true bytes wire]
  exact ell_nested_error data third true bytes wire ell consumed decoded _ nested (fun _ => Or.inr rfl) (fun _ _ => compare)

theorem ell_strict_rejects_nested_afl_message_length (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (ell : extended_link_layer.ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, consumed))
    (tail : List U8) (nestedWire : bytes.drop consumed.val = 0x90#u8 :: tail)
    (header : AflHeaderProof.HeaderFields) (length : U16)
    (compatible : AflHeaderProof.expected (0x90#u8 :: tail) = .Ok header)
    (present : header.messageLength = some length)
    (compare : Str.Insts.CoreCmpPartialEqStr.eq (toStr "AFL message length")
      (toStr "AFL message length") = ok true) :
    parse_application_layer_strict_afl data = ok (.Err (.InvalidPayload (toStr "AFL message length"))) := by
  apply ell_strict_propagates_afl_length data third bytes wire ell consumed decoded _ compare
  intro payload suffix
  unfold parse_ell_application
  have wire := suffix.trans nestedWire
  exact strict_afl_rejects_message_length payload tail wire header length (by simpa only [wire] using compatible) present

theorem ell_compatible_nested_error (data : Slice U8) (third : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (ell : extended_link_layer.ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, consumed))
    (error : ApplicationLayerError)
    (nested : ∀ payload : Slice U8, payload.val = bytes.drop consumed.val →
      parse_ell_application payload false = ok (.Err error)) :
    parse data = ok (.Err .MissingControlInformation) := by
  unfold parse UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from
  rw [ell_nested_dispatch data third false bytes wire]
  exact ell_nested_error data third false bytes wire ell consumed decoded error nested
    (fun impossible => by cases impossible) (fun impossible _ => by cases impossible)

inductive EllChainEndingAt (leaf : List U8) : List U8 → Prop where
  | leaf : EllChainEndingAt leaf leaf
  | prepend (third : Bool) (header tail : List U8)
      (width : header.length = if third then 10 else 2) (nested : EllChainEndingAt leaf tail) :
      EllChainEndingAt leaf (ellNestedCi third :: (header ++ tail))

def ellDepth : List U8 → Nat
  | [] => 0
  | ci :: tail =>
    if ci = 0x8C#u8 ∧ 2 ≤ tail.length then
      1 + ellDepth (tail.drop 2)
    else if ci = 0x8E#u8 ∧ 10 ≤ tail.length then
      1 + ellDepth (tail.drop 10)
    else 0
termination_by wire => wire.length
decreasing_by all_goals simp

theorem ellDepth_bytes (wire : List U8) : 3 * ellDepth wire ≤ wire.length := by
  fun_induction ellDepth wire <;> simp_all [Nat.mul_add] <;> omega

theorem ellDepth_prepend (third : Bool) (header tail : List U8)
    (width : header.length = if third then 10 else 2) :
    ellDepth (ellNestedCi third :: (header ++ tail)) = 1 + ellDepth tail := by
  cases third <;> simp_all [ellNestedCi, ellDepth]

theorem ellDepth_leaf_bound (leaf wire : List U8) (chain : EllChainEndingAt leaf wire) :
    3 * ellDepth wire + leaf.length ≤ wire.length + 3 * ellDepth leaf := by
  induction chain with
  | leaf => omega
  | prepend third header tail width _ smaller =>
    rw [ellDepth_prepend third header tail width]
    cases third <;> simp_all <;> omega

#print axioms ellDepth_bytes
#print axioms ellDepth_leaf_bound

abbrev CompleteEllChain := EllChainEndingAt []

private theorem ell_header_complete (third : Bool) (header tail : List U8)
    (width : header.length = if third then 10 else 2) :
    ∃ ell consumed, ExtendedLinkProof.expected (ellNestedFormat third) (header ++ tail) = .Ok (ell, consumed) ∧
      ExtendedLinkProof.expected (ellNestedFormat third) header = .Ok (ell, consumed) ∧
      consumed.val = header.length := by
  cases third with
  | false =>
    rcases header with _ | ⟨cc, _ | ⟨access, rest⟩⟩ <;>
      simp_all [ellNestedFormat, ExtendedLinkProof.expected]
  | true =>
    rcases header with _ | ⟨cc, _ | ⟨access, _ | ⟨low, _ | ⟨high, _ |
      ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all [ellNestedFormat, ExtendedLinkProof.expected]

private theorem ell_chain_parse (bytes : List U8) (chain : CompleteEllChain bytes) (strict : Bool) :
    ∀ data : Slice U8, data.val = bytes → UserDataBlock.parse data strict = ok (.Err .MissingControlInformation) := by
  induction chain with
  | leaf =>
    intro data wire
    unfold UserDataBlock.parse
    simp [core.slice.Slice.is_empty, wire]
  | prepend third header tail width _ descend =>
    intro data wire
    obtain ⟨ell, consumed, decoded, _, count⟩ := ell_header_complete third header tail width
    rw [ell_nested_dispatch data third strict (header ++ tail) wire]
    have nested : ∀ payload : Slice U8, payload.val = (header ++ tail).drop consumed.val →
        parse_ell_application payload strict = ok (.Err .MissingControlInformation) := by
      intro payload suffix
      have payloadWire : payload.val = tail := by simpa [count] using suffix
      unfold parse_ell_application
      exact descend payload payloadWire
    simpa using ell_nested_error data third strict (header ++ tail) wire ell consumed decoded
      .MissingControlInformation nested (fun _ => Or.inl rfl) (fun _ impossible => by cases impossible)

theorem ell_compatible_complete_chain (data : Slice U8) (chain : CompleteEllChain data.val) :
    parse data = ok (.Err .MissingControlInformation) :=
  ell_chain_parse data.val chain false data rfl

theorem ell_strict_complete_chain (data : Slice U8) (chain : CompleteEllChain data.val) :
    parse_application_layer_strict_afl data = ok (.Err .MissingControlInformation) :=
  ell_chain_parse data.val chain true data rfl

def noTransportPayload (bytes : List U8) (ell : Option extended_link_layer.ExtendedLinkLayer) :
    core.result.Result UserDataBlock ApplicationLayerError → Prop :=
  fun outcome => ∃ payload : Slice U8, payload.val = bytes ∧
    outcome = .Ok (.VariableDataStructureWithoutTplHeader ell payload)

private theorem ell_nested_no_transport (data : Slice U8) (third strict : Bool) (bytes : List U8)
    (wire : data.val = ellNestedCi third :: bytes)
    (ell : extended_link_layer.ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected (ellNestedFormat third) bytes = .Ok (ell, consumed))
    (leafPayload : List U8)
    (nested : ∀ payload : Slice U8, payload.val = bytes.drop consumed.val →
      parse_ell_application payload strict ⦃ outcome => ∃ inner, noTransportPayload leafPayload inner outcome ⦄) :
    UserDataBlock.parse data strict ⦃ noTransportPayload leafPayload (some ell) ⦄ := by
  rw [ell_nested_dispatch data third strict bytes wire]
  let ellBytes := data.drop 1#usize
  have ellWire : ellBytes.val = bytes := by simp [ellBytes, wire]
  have valid := ExtendedLinkProof.parse_exact ellBytes (ellNestedFormat third)
  rw [ellWire, decoded] at valid
  have enough : consumed.val ≤ bytes.length :=
    ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
  have offsetBounds : 1 + consumed.val ≤ data.length := by simp [wire]; omega
  have noOverflow : (1#usize).val + consumed.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    exact offsetBounds.trans (Slice.length_ineq data)
  unfold parse_extended_nested
  cases third
  all_goals
    simp [ellNestedFormat] at valid
    simp only [ellNestedControl, Bool.false_eq_true, ↓reduceIte]
    have hasCi : 1 ≤ data.val.length := by simp [wire]
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, hasCi,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ← show ellBytes = data.drop 1#usize from rfl,
      valid]
    apply spec_bind (UScalar.add_spec (x := 1#usize) (y := consumed) noOverflow)
    intro offset offsetEq
    have existsPayload : offset.val ≤ data.length := by simpa [offsetEq] using offsetBounds
    have nestedBytes : (data.drop offset).val = bytes.drop consumed.val := by simp [wire, offsetEq]
    simp [existsPayload]
    apply spec_bind (nested (data.drop offset) nestedBytes)
    rintro _ ⟨inner, payload, sameBytes, rfl⟩
    exact (spec_ok _).2 ⟨payload, sameBytes, rfl⟩

private theorem ell_chain_no_transport (byte : U8) (payload : List U8)
    (control : byte = 0x51#u8 ∨ byte = 0x78#u8) (bytes : List U8)
    (chain : EllChainEndingAt (byte :: payload) bytes) (strict : Bool) :
    ∀ data : Slice U8, data.val = bytes →
      UserDataBlock.parse data strict ⦃ outcome => ∃ inner, noTransportPayload payload inner outcome ⦄ := by
  induction chain with
  | leaf =>
    intro data wire
    apply spec_mono (no_transport_mode data byte payload strict wire control)
    intro result accepted
    exact ⟨none, accepted⟩
  | prepend third header tail width _ descend =>
    intro data wire
    obtain ⟨ell, consumed, decoded, _, count⟩ := ell_header_complete third header tail width
    have checked := ell_nested_no_transport data third strict _ wire ell consumed decoded payload (by
      intro nested suffix
      unfold parse_ell_application
      exact descend nested (by simpa [count] using suffix))
    exact spec_mono checked (fun _ accepted => ⟨some ell, accepted⟩)

def ellNoTransportOutcome (third : Bool) (header payload : List U8)
    (outcome : core.result.Result UserDataBlock ApplicationLayerError) : Prop :=
  ∃ ell consumed, ExtendedLinkProof.expected (ellNestedFormat third) header = .Ok (ell, consumed) ∧
    consumed.val = header.length ∧ noTransportPayload payload (some ell) outcome

theorem ell_no_transport_chain (data : Slice U8) (third strict : Bool) (header tail : List U8)
    (wire : data.val = ellNestedCi third :: (header ++ tail))
    (width : header.length = if third then 10 else 2)
    (byte : U8) (payload : List U8) (control : byte = 0x51#u8 ∨ byte = 0x78#u8)
    (nested : EllChainEndingAt (byte :: payload) tail) :
    UserDataBlock.parse data strict ⦃ ellNoTransportOutcome third header payload ⦄ := by
  obtain ⟨ell, consumed, decoded, outer, count⟩ := ell_header_complete third header tail width
  apply spec_mono (ell_nested_no_transport data third strict _ wire ell consumed decoded payload (by
    intro inside suffix
    unfold parse_ell_application
    exact ell_chain_no_transport byte payload control tail nested strict inside (by simpa [count] using suffix)))
  intro result accepted
  exact ⟨ell, consumed, outer, count, accepted⟩

theorem ell_compatible_no_transport_chain (data : Slice U8) (third : Bool) (header tail : List U8)
    (wire : data.val = ellNestedCi third :: (header ++ tail))
    (width : header.length = if third then 10 else 2)
    (byte : U8) (payload : List U8) (control : byte = 0x51#u8 ∨ byte = 0x78#u8)
    (nested : EllChainEndingAt (byte :: payload) tail) :
    parse data ⦃ ellNoTransportOutcome third header payload ⦄ :=
  ell_no_transport_chain data third false header tail wire width byte payload control nested

theorem ell_strict_no_transport_chain (data : Slice U8) (third : Bool) (header tail : List U8)
    (wire : data.val = ellNestedCi third :: (header ++ tail))
    (width : header.length = if third then 10 else 2)
    (byte : U8) (payload : List U8) (control : byte = 0x51#u8 ∨ byte = 0x78#u8)
    (nested : EllChainEndingAt (byte :: payload) tail) :
    parse_application_layer_strict_afl data ⦃ ellNoTransportOutcome third header payload ⦄ :=
  ell_no_transport_chain data third true header tail wire width byte payload control nested

#print axioms ell_compatible_no_transport_chain
#print axioms ell_strict_no_transport_chain

#print axioms ell_compatible_complete_chain
#print axioms ell_strict_complete_chain

#print axioms empty_correct
#print axioms invalid_control_correct
#print axioms reset_short_correct
#print axioms reset_correct
#print axioms select_length_error
#print axioms select_correct
#print axioms no_transport_correct
#print axioms ell_strict_header_truncated
#print axioms ell_compatible_header_truncated
#print axioms ell_strict_missing_application
#print axioms ell_compatible_missing_application
#print axioms ell_strict_propagates_afl_length
#print axioms ell_strict_rejects_nested_afl_message_length
#print axioms ell_compatible_nested_error

end ApplicationEntry
