import ProductionEllIiPublicProof
import ProductionEllIiHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.extended_link_layer m_bus_application_layer.m_bus_core

namespace ProductionEllIiInner

abbrev Selection := core.result.Result Bool ApplicationLayerError

abbrev forbidden (byte : U8) (upper : U8) : Prop :=
  byte = 0x86#u8 ∨ 0x8C#u8 ≤ byte ∧ byte ≤ upper

noncomputable def selection (data : Slice U8) (strict : Bool) : Result Selection := do
  match data.val.head? with
  | none => ok (if strict then .Err .MissingControlInformation else .Ok false)
  | some byte =>
    if forbidden byte 0x8F#u8 then ok (.Err (.InvalidControlInformation byte))
    else if byte = 0x90#u8 then ok (.Ok true)
    else
      let ci ← ControlInformation.from byte
      match ci with
      | .Ok _ => ok (.Ok true)
      | .Err error => ok (if strict then .Err error else .Ok false)

theorem selection_exact (data : Slice U8) (strict : Bool) :
    UserDataBlock.has_ell_ii_inner_ci data strict = selection data strict := by
  unfold UserDataBlock.has_ell_ii_inner_ci selection
  rw [ProductionPublicDispatch.first_byte data, bind_ok]
  cases head : data.val.head? with
  | none => cases strict <;> rfl
  | some byte =>
    simp only
    split
    · simp only [bind_ok, ↓reduceIte]
      rfl
    · rename_i different
      have ne : byte ≠ 134#u8 := fun eq => different (by rw [eq]; rfl)
      by_cases lower : 140#u8 ≤ byte
      · by_cases high : byte ≤ 143#u8
        · simp [ne, lower, high]
        · simp only [forbidden, ne, lower, high, and_false, false_or, ↓reduceIte, bind_ok,
            Bool.false_eq_true]
          by_cases afl : byte = 144#u8
          · simp [afl]
          · simp only [afl, ↓reduceIte]
            congr 1
            funext parsed
            cases parsed <;> cases strict <;> rfl
      · simp only [forbidden, ne, lower, false_and, false_or, ↓reduceIte, bind_ok, Bool.false_eq_true]
        by_cases afl : byte = 144#u8
        · simp [afl]
        · simp only [afl, ↓reduceIte]
          congr 1
          funext parsed
          cases parsed <;> cases strict <;> rfl

#print axioms selection_exact


abbrev Output := ProductionApplicationEntry.Output

def attach (ell : ExtendedLinkLayer) (block : UserDataBlock) : UserDataBlock :=
  match block with
  | .VariableDataStructureWithLongTplHeader _ auth header bytes =>
    .VariableDataStructureWithLongTplHeader (some ell) auth header bytes
  | .VariableDataStructureWithShortTplHeader _ auth header bytes =>
    .VariableDataStructureWithShortTplHeader (some ell) auth header bytes
  | .VariableDataStructureWithoutTplHeader _ bytes =>
    .VariableDataStructureWithoutTplHeader (some ell) bytes
  | .ApplicationMessage message =>
    .ApplicationMessage { message with extended_link_layer := some ell }
  | _ => block

theorem attachment_exact (ell : ExtendedLinkLayer) (block : UserDataBlock) :
    block.with_ell_ii ell = ok (attach ell block) := by
  cases block <;> rfl

noncomputable def outerFallback (ell : ExtendedLinkLayer) (byte : U8)
    (payload : Slice U8) : Result Output := do
  let status ← m_bus_application_layer.«_».StatusField.from_bits_truncate ell.communication_control
  let configuration ← ConfigurationField.from_bytes 0#u8 0#u8
  ok (.Ok (.VariableDataStructureWithShortTplHeader (some ell) none
    ⟨byte, ell.access_number, status, configuration⟩ payload))

noncomputable def afterSecurity (ell : ExtendedLinkLayer) (byte : U8) (payload : Slice U8)
    (strict encrypted : Bool) : Result Output := do
  if encrypted then outerFallback ell byte payload else
    let admitted ← selection payload strict
    match admitted with
    | .Err error => ok (.Err error)
    | .Ok false => outerFallback ell byte payload
    | .Ok true =>
      let inner ← ProductionApplicationEntry.outcome payload strict
      match inner with
      | .Err error => ok (.Err error)
      | .Ok value => ok (.Ok (attach ell value))

noncomputable def outcome (data : Slice U8) (byte : U8) (strict : Bool) : Result Output := do
  match ExtendedLinkProof.expected .FormatII (data.val.drop 1) with
  | .Err error => ok (.Err error)
  | .Ok (ell, _) =>
    let encrypted ← ell.is_encrypted
    afterSecurity ell byte (data.drop 9#usize) strict encrypted

private theorem size (bytes : List U8) (ell : ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected .FormatII bytes = .Ok (ell, consumed)) :
    consumed = 8#usize := by
  rcases bytes with _ | ⟨cc, _ | ⟨access, _ | ⟨s0, _ | ⟨s1, _ |
    ⟨s2, _ | ⟨s3, _ | ⟨low, _ | ⟨high, tail⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [ExtendedLinkProof.expected] at decoded
  exact decoded.2.symm

theorem exact_outcome (data : Slice U8) (byte : U8) (strict : Bool) :
    UserDataBlock.proof_dispatch_ell_ii data byte strict = outcome data byte strict := by
  unfold UserDataBlock.proof_dispatch_ell_ii outcome
  by_cases fits : 1 ≤ data.val.length
  · have bound : (1#usize).val ≤ data.length := by simpa using fits
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      ite_eq_left bound, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, ExtendedLinkProof.parse_exact]
    have dropped : (data.drop 1#usize).val = data.val.drop 1 := by simp [Slice.drop]
    rw [dropped]
    cases decoded : ExtendedLinkProof.expected .FormatII (data.val.drop 1) with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok fields =>
      obtain ⟨ell, count⟩ := fields
      have width := size _ _ _ decoded
      have payloadFits := ExtendedLinkProof.consumed_expected_in_bounds .FormatII (data.val.drop 1)
        (ell, count) decoded
      have nine : 9 ≤ data.val.length := by simp [width] at payloadFits; omega
      subst count
      have added : (1#usize + 8#usize : Result Usize) = ok 9#usize := by
        have checked := Usize.add_spec (x := 1#usize) (y := 8#usize) (by scalar_tac)
        generalize evaluated : (1#usize + 8#usize : Result Usize) = result
        rw [evaluated] at checked
        cases result using Result.cases <;> simp_all
        exact UScalar.eq_of_val_eq (by simpa using checked)
      simp [added, nine, selection_exact, afterSecurity, outerFallback,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      congr 1
      funext encrypted
      cases encrypted <;> simp
      congr 1
      funext admitted
      cases admitted with
      | Err error => simp
      | Ok allowed =>
        cases allowed <;> simp
        rw [ProductionPublicDispatch.exact]
        congr 1
        funext nested
        cases nested <;> simp [attachment_exact]
  · have empty : data.val = [] := List.length_eq_zero_iff.mp (by omega)
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      empty, ExtendedLinkProof.expected]


theorem dispatches (data : Slice U8) (strict : Bool) (head : data.val.head? = some 0x8D#u8) :
    UserDataBlock.parse data strict = outcome data 0x8D#u8 strict := by
  have selected : ProductionApplicationEntry.controlOutcome data 0x8D#u8 =
      ok (.Ok .ExtendedLinkLayerII) := rfl
  rw [ProductionPublicDispatch.exact]
  simp [ProductionApplicationEntry.outcome, head, selected, ProductionApplicationEntry.route, exact_outcome]

theorem compatible_exact (data : Slice U8) (head : data.val.head? = some 0x8D#u8) :
    parse_application_layer data = outcome data 0x8D#u8 false :=
  dispatches data false head

theorem strict_afl_exact (data : Slice U8) (head : data.val.head? = some 0x8D#u8) :
    parse_application_layer_strict_afl data = outcome data 0x8D#u8 true :=
  dispatches data true head

theorem forbidden_rejected (data : Slice U8) (strict : Bool) (byte : U8)
    (head : data.val.head? = some byte) (reserved : forbidden byte 0x8F#u8) :
    UserDataBlock.has_ell_ii_inner_ci data strict = ok (.Err (.InvalidControlInformation byte)) := by
  rw [selection_exact]
  simp [selection, head, reserved]

theorem empty_selection (data : Slice U8) (strict : Bool) (empty : data.val = []) :
    UserDataBlock.has_ell_ii_inner_ci data strict =
      ok (if strict then .Err .MissingControlInformation else .Ok false) := by
  rw [selection_exact]
  simp [selection, empty]

#print axioms attachment_exact
#print axioms forbidden_rejected
#print axioms empty_selection
#print axioms exact_outcome
#print axioms dispatches

end ProductionEllIiInner
