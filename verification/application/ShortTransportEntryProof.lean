import ApplicationEntry
import ShortTransportHeaderProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.m_bus_core

namespace ShortTransportEntryProof

def supported (ci : U8) : Prop :=
  ci.val = 0x5A ∨ ci.val = 0x7A ∨ (0xA0 ≤ ci.val ∧ ci.val ≤ 0xAF)

private def controlMeaning (ci : U8) : ControlInformation :=
  if ci.val = 0x5A then .DataSentWithShortTransportLayer else .ApplicationLayerShortTransport

private def encryptedCi (index : Fin 16) : U8 :=
  U8.ofNatCore (0xA0 + index.val) (by have := index.isLt; change 160 + index.val < 256; omega)

private theorem control_correct (ci : U8) (valid : supported ci) :
    ControlInformation.from ci = ok (.Ok (controlMeaning ci)) := by
  rcases valid with low | ordinary | ⟨minimum, maximum⟩
  · have same : ci = 0x5A#u8 := UScalar.eq_of_val_eq low
    subst ci
    rfl
  · have same : ci = 0x7A#u8 := UScalar.eq_of_val_eq ordinary
    subst ci
    rfl
  · let index : Fin 16 := ⟨ci.val - 0xA0, by omega⟩
    have same : ci = encryptedCi index := by
      apply UScalar.eq_of_val_eq
      simp [encryptedCi, index]
      omega
    rw [same]
    generalize index = n
    fin_cases n <;> rfl

def agrees (ci : U8) (transport : List U8) :
    core.result.Result UserDataBlock ApplicationLayerError → Prop :=
  match transport with
  | _ :: _ :: _ :: _ :: bytes => fun result =>
    ∃ (header : ShortTplHeader) (payload : Slice U8),
      OmsShortTransport.agrees ci transport (.Ok header) ∧ payload.val = bytes ∧
        result = .Ok (.VariableDataStructureWithShortTplHeader none none header payload)
  | _ => fun result => result = .Err .InsufficientData

set_option maxHeartbeats 3000000 in
theorem short_transport_correct (data : Slice U8) (ci : U8) (tail : List U8) (strict : Bool)
    (wire : data.val = ci :: tail) (valid : supported ci) :
    UserDataBlock.parse data strict
      ⦃ agrees ci (if ci = 0xA0#u8 then tail.drop 1 else tail) ⦄ := by
  have different : ci ≠ 0x90#u8 := by
    intro eq
    subst ci
    simp [supported] at valid
  have control := control_correct ci valid
  let offset : Usize := if ci = 0xA0#u8 then 2#usize else 1#usize
  let transport := data.drop offset
  have selected :
      (if ci = 0xA0#u8 then ok 2#usize else ok 1#usize) = ok offset := by
    unfold offset
    split <;> rfl
  have bytes : transport.val = if ci = 0xA0#u8 then tail.drop 1 else tail := by
    unfold transport offset
    split <;> simp [*]
  rw [← bytes]
  unfold UserDataBlock.parse
  by_cases command : ci.val = 0x5A
  all_goals
    simp [controlMeaning, command] at control
    simp [core.slice.Slice.is_empty, Slice.index_usize, wire, different, control,
      core.result.Result.Insts.CoreOpsTry.branch, selected]
    by_cases fits : offset.val ≤ data.val.length
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
        core.option.Option.ok_or, ← show transport = data.drop offset from rfl]
      apply spec_bind (OmsShortTransport.parse_correct transport ci)
      intro outcome parsed
      rcases transportWire : transport.val with _ | ⟨access, _ | ⟨status, _ | ⟨low, _ | ⟨high, payload⟩⟩⟩⟩
      all_goals simp [OmsShortTransport.agrees, transportWire] at parsed
      all_goals try
        subst outcome
        simp [agrees, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      cases outcome with
      | Err error => simp at parsed
      | Ok header =>
        simp [agrees, transportWire]
        exact parsed
    · have emptyTransport : transport.val = [] := by
        simp [transport, List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_ge fits))]
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
        core.option.Option.ok_or, agrees, emptyTransport,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem strict_short_transport_correct (data : Slice U8) (ci : U8) (tail : List U8)
    (wire : data.val = ci :: tail) (valid : supported ci) :
    parse_application_layer_strict_afl data
      ⦃ agrees ci (if ci = 0xA0#u8 then tail.drop 1 else tail) ⦄ :=
  short_transport_correct data ci tail true wire valid

theorem compatible_short_transport_correct (data : Slice U8) (ci : U8) (tail : List U8)
    (wire : data.val = ci :: tail) (valid : supported ci) :
    UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from data
      ⦃ agrees ci (if ci = 0xA0#u8 then tail.drop 1 else tail) ⦄ :=
  short_transport_correct data ci tail false wire valid

#print axioms strict_short_transport_correct
#print axioms compatible_short_transport_correct

end ShortTransportEntryProof
