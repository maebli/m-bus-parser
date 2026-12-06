import ProductionApplicationEntry

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.m_bus_core

namespace ProductionApplicationEntry

abbrev Output := core.result.Result UserDataBlock ApplicationLayerError

def allowsEmptyReset : Bool := false

def emptyReset : Output :=
  if allowsEmptyReset then .Ok (.ResetAtApplicationLevel .Unspecified) else .Err .InsufficientData

def FirstLaw (data : Slice U8) : Prop :=
  m_bus_application_layer.core.slice.Slice.first data = ok data.val.head?

def AuthMarkerLaw (data : Slice U8) : Prop :=
  m_bus_application_layer.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqShared core.cmp.PartialEqU8) data.val.head? (some 0x90#u8) =
    ok (decide (data.val.head? = some 0x90#u8))

noncomputable def route (data : Slice U8) (strict : Bool) (byte : U8)
    (control : ControlInformation) : Result Output :=
  match control with
  | .ResetAtApplicationLevel =>
    match data.val[1]? with
    | none => ok emptyReset
    | some value => do
      let subcode ← ApplicationResetSubcode.from value
      ok (.Ok (.ResetAtApplicationLevel subcode))
  | .SendData | .ApplicationLayerNoTransport =>
    ok (.Ok (.VariableDataStructureWithoutTplHeader none (data.drop 1#usize)))
  | .SelectSlave => UserDataBlock.proof_dispatch_select data
  | .ResponseWithVariableDataStructure _ | .DataSentWithLongTransportLayer =>
    UserDataBlock.proof_dispatch_long data control byte
  | .ResponseWithFixedDataStructure => UserDataBlock.proof_dispatch_fixed data byte
  | .ApplicationLayerShortTransport | .DataSentWithShortTransportLayer =>
    UserDataBlock.proof_dispatch_short data byte
  | .ExtendedLinkLayerI | .ExtendedLinkLayerIII =>
    UserDataBlock.proof_dispatch_nested_ell data control strict
  | .ExtendedLinkLayerII => UserDataBlock.proof_dispatch_ell_ii data byte strict
  | _ => UserDataBlock.proof_dispatch_message data control

noncomputable def controlOutcome (data : Slice U8) (byte : U8) :
    Result (core.result.Result ControlInformation ApplicationLayerError) :=
  match byte with
  | 146#uscalar =>
    if data.len < 5#usize then ok (.Ok (.HashProcedure 2#u8)) else ControlInformation.from byte
  | 147#uscalar =>
    if data.len < 5#usize then ok (.Ok (.HashProcedure 3#u8)) else ControlInformation.from byte
  | _ => ControlInformation.from byte

attribute [local irreducible] ControlInformation.from

noncomputable def outcome (data : Slice U8) (strict : Bool) : Result Output :=
  match data.val.head? with
  | none => ok (.Err .MissingControlInformation)
  | some byte =>
    if byte = 0x90#u8 then UserDataBlock.parse_authenticated data strict
    else do
      let selected ← controlOutcome data byte
      match selected with
      | .Ok control => route data strict byte control
      | .Err error => ok (.Err error)

attribute [local cbv_eval] Aeneas.Std.bind_ok

private theorem selector_exact (data : Slice U8) (byte : U8) :
    UserDataBlock.proof_dispatch_control data byte = controlOutcome data byte := by
  unfold UserDataBlock.proof_dispatch_control controlOutcome
  split
  · simp
    split
    · cbv
    · simp_all
  · simp
    split
    · cbv
    · simp_all
  · simp

private theorem no_transport_suffix (data : Slice U8) (enough : 1 ≤ data.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.get ⟨1#usize, data.len⟩ data =
      ok (some (data.drop 1#usize)) := by
  have bound : (1#usize) ≤ data.len := by simpa using enough
  simp [core.slice.index.SliceIndexRangeUsizeSlice.get, bound]
  apply Slice.ext
  simp [List.slice]

theorem parser_exact (data : Slice U8) (strict : Bool)
    (first : FirstLaw data) (marker : AuthMarkerLaw data) :
    UserDataBlock.parse data strict = outcome data strict := by
  unfold UserDataBlock.parse outcome
  rw [first, bind_ok, marker]
  rcases wire : data.val with _ | ⟨byte, rest⟩
  · simp [wire, core.slice.Slice.is_empty]
  · by_cases afl : byte = 0x90#u8
    · simp [wire, afl]
    · have suffix := no_transport_suffix data (by simp [wire])
      simp [wire, afl, core.slice.Slice.is_empty, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        selector_exact]
      congr 1
      funext selected
      cases selected with
      | Err error => simp
      | Ok known =>
        cases known <;> simp [route, emptyReset, allowsEmptyReset, suffix, core.slice.Slice.get, core.slice.index.Usize.get]
        rfl

theorem compatible_exact (data : Slice U8) (first : FirstLaw data) (marker : AuthMarkerLaw data) :
    parse_application_layer data = outcome data false :=
  parser_exact data false first marker

theorem strict_afl_exact (data : Slice U8) (first : FirstLaw data) (marker : AuthMarkerLaw data) :
    parse_application_layer_strict_afl data = outcome data true :=
  parser_exact data true first marker

theorem invalid_ci_forwarded (data : Slice U8) (strict : Bool) (byte : U8)
    (first : FirstLaw data) (marker : AuthMarkerLaw data)
    (head : data.val.head? = some byte) (ordinary : byte ≠ 0x90#u8)
    (invalid : controlOutcome data byte = ok (.Err (.InvalidControlInformation byte))) :
    UserDataBlock.parse data strict = ok (.Err (.InvalidControlInformation byte)) := by
  rw [parser_exact data strict first marker]
  simp [outcome, head, ordinary, invalid]

#print axioms compatible_exact
#print axioms strict_afl_exact
#print axioms invalid_ci_forwarded

end ProductionApplicationEntry
