import FormatSignatureOnWire
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionFormatFrame

abbrev ParseError := m_bus_application_layer.m_bus_core.ApplicationLayerError
abbrev Outcome := core.result.Result compact.FormatFrame ParseError

def afterSignature (valid : List U8 → Bool) (length low high : U8) (bytes : List U8) (out : Outcome) : Prop :=
  let expected := low.val + 256 * high.val
  let actual := (CompactSignature.signature bytes).toNat
  if expected ≠ actual then
    match out with
    | .Err (.ChecksumMismatch stored computed) => stored.val = expected ∧ computed.val = actual
    | _ => False
  else if valid bytes then
    match out with
    | .Ok frame => frame.length = length ∧ frame.signature.val = expected ∧ frame.descriptors.val = bytes
    | _ => False
  else out = .Err (.InvalidPayload (toStr "format descriptor"))

def DescriptorLaw (valid : List U8 → Bool) : Prop := ∀ frame : compact.FormatFrame,
  compact.check_descriptors frame =
    ok (if valid frame.descriptors.val then .Ok () else .Err (.InvalidPayload (toStr "format descriptor")))

noncomputable def finish (length low high : U8) (bytes : Slice U8) : Result Outcome := do
  let i2 ←
    lift (core.num.U16.from_le_bytes (Array.make 2#usize [ low, high ]))
  let actual ← compact.format_signature bytes
  if i2 != actual
  then
    ok (core.result.Result.Err
      (m_bus_core.ApplicationLayerError.ChecksumMismatch i2 actual))
  else
    let r ←
      compact.check_descriptors
        { length, signature := i2, descriptors := bytes }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok
        { length, signature := i2, descriptors := bytes })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        compact.FormatFrame (core.convert.FromSame
        m_bus_core.ApplicationLayerError) residual

theorem finish_correct (valid : List U8 → Bool) (law : DescriptorLaw valid) (length low high : U8) (bytes : Slice U8) :
    finish length low high bytes ⦃ out => afterSignature valid length low high bytes.val out ⦄ := by
  unfold finish
  apply spec_bind (WireBytes.littleEndianWord low high)
  intro stored storedValue
  apply spec_bind (CompactSignature.signature_correct bytes)
  intro computed computedBits
  have computedValue : computed.val = (CompactSignature.signature bytes.val).toNat :=
    congrArg BitVec.toNat computedBits
  by_cases same : stored = computed
  · have sameValue := (storedValue.symm.trans (congrArg UScalar.val same)).trans computedValue
    cases allowed : valid bytes.val <;>
      simp [same, law _, allowed, afterSignature, sameValue, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        spec_ok, computedValue]
  · have distinct : low.val + 256 * high.val ≠ (CompactSignature.signature bytes.val).toNat :=
      fun equal => same (UScalar.eq_of_val_eq (storedValue.trans (equal.trans computedValue.symm)))
    simp [same, afterSignature, distinct, storedValue, computedValue, spec_ok]

def agrees (valid : List U8 → Bool) (wire : List U8) (out : Outcome) : Prop :=
  match wire with
  | length :: low :: high :: rest =>
      if length.val = 0 then afterSignature valid length low high rest out
      else if length.val < 2 then out = .Err (.InvalidPayload (toStr "format length"))
      else
        let count := length.val - 2
        if count > rest.length then out = .Err .InsufficientData
        else if (rest.drop count).any (fun byte => byte != 0x2F#u8) then
          out = .Err (.InvalidPayload (toStr "format padding"))
        else afterSignature valid length low high (rest.take count) out
  | _ => out = .Err .InsufficientData

private theorem accepted_body (valid : List U8 → Bool) (length low high : U8)
    (body : List U8) (frame : compact.FormatFrame)
    (checked : afterSignature valid length low high body (.Ok frame)) :
    valid frame.descriptors.val = true := by
  by_cases same : low.val + 256 * high.val = (CompactSignature.signature body).toNat
  · cases allowed : valid body <;> simp [afterSignature, same, allowed] at checked
    rw [checked.2.2, allowed]
  · simp [afterSignature, same] at checked

theorem accepted_descriptors (valid : List U8 → Bool) (wire : List U8) (frame : compact.FormatFrame)
    (checked : agrees valid wire (.Ok frame)) :
    valid frame.descriptors.val = true := by
  rcases wire with _ | ⟨length, _ | ⟨low, _ | ⟨high, rest⟩⟩⟩ <;>
    simp only [agrees] at checked
  all_goals try contradiction
  split at checked
  · exact accepted_body _ _ _ _ _ _ checked
  · split at checked <;> try contradiction
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    exact accepted_body _ _ _ _ _ _ checked

theorem short_input (data : Slice U8) (short : data.val.length < 3) :
    compact.FormatFrame.parse data = ok (.Err .InsufficientData) := by
  simp [compact.FormatFrame.parse, show ¬ data.len ≥ 3#usize by scalar_tac]

noncomputable abbrev anyPadding := m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  compact.FormatFrame.parse.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool

def PaddingLaw : Prop := ∀ bytes : Slice U8,
  anyPadding ⟨bytes, 0⟩ () ⦃ pair => pair.1 = bytes.val.any (fun byte => byte != 0x2F#u8) ⦄

theorem padding_byte (byte : U8) :
    compact.FormatFrame.parse.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () byte =
      ok (byte != 0x2F#u8, ()) := rfl

theorem parse_correct (data : Slice U8) (valid : List U8 → Bool) (validity : DescriptorLaw valid)
    (padding : PaddingLaw) : compact.FormatFrame.parse data ⦃ agrees valid data.val ⦄ := by
  unfold compact.FormatFrame.parse
  rcases wire : data.val with _ | ⟨length, _ | ⟨low, _ | ⟨high, tail⟩⟩⟩
  all_goals simp [Slice.index_usize, wire, agrees]
  simp only [Usize.sub]
  step
  step; (simp [wire] at *; omega)
  step; try (simp [Slice.length, wire] at *; omega)
  have payload : rest.val = tail := by
    simp [wire] at i1_post
    simpa [i1_post, wire, List.slice] using rest_post
  by_cases zero : length = 0#u8
  · change _ ⦃ out => agrees valid (length :: low :: high :: tail) out ⦄
    cases accepted : valid tail <;>
      simpa [finish, agrees, zero, payload, validity _, accepted, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        using (finish_correct valid validity 0#u8 low high rest)
  · simp only [zero, ↓reduceIte]
    have nonzero : length.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    let width := core.convert.num.FromUsizeU8.from length
    have widthValue : width.val = length.val := core.convert.num.FromUsizeU8.from_val_eq _
    have sub := Usize.checked_sub_bv_spec width 2#usize
    cases subtracted : width.checked_sub 2#usize with
    | none =>
      simp only [subtracted] at sub
      have small : length.val < 2 := by change width.val < 2 at sub; omega
      change _ ⦃ out => agrees valid (length :: low :: high :: tail) out ⦄
      simp [lift, show (core.convert.num.FromUsizeU8.from length).checked_sub 2#usize = none from subtracted,
        core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, agrees, nonzero, small, spec_ok]
    | some count =>
      simp only [subtracted] at sub
      have countValue : count.val = length.val - 2 := by simpa [widthValue] using sub.2.1
      have enough : ¬length.val < 2 := by have h : 2 ≤ width.val := sub.1; omega
      simp only [lift, bind_ok, show (core.convert.num.FromUsizeU8.from length).checked_sub 2#usize = some count from subtracted, core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch]
      by_cases fits : count.val ≤ rest.val.length
      · let descriptors := Slice.from (rest.val.take count.val) ((List.length_take_le _ _).trans (fits.trans rest.property))
        have first : core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨count⟩ rest = ok (some descriptors) := by
          simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, descriptors]
        have last : core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨count⟩ rest = ok (some (rest.drop count)) := by
          simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits]
        simp [core.slice.Slice.get, first, last, core.slice.Slice.iter]
        apply spec_bind (padding (rest.drop count))
        intro ⟨bad, _⟩ flag
        have flagValue : bad = (rest.val.drop count.val).any (fun byte => byte != 0x2F#u8) := by
          simpa only [Prod.fst, Slice.getElem!_val_drop] using flag
        have present : ¬length.val - 2 > tail.length := by simpa [countValue, payload] using Nat.not_lt.mpr fits
        have bytes : descriptors.val = tail.take (length.val - 2) := by simp [descriptors, countValue, payload]
        rw [payload, countValue] at flagValue
        cases bad
        · change _ ⦃ out => agrees valid (length :: low :: high :: tail) out ⦄
          cases accepted : valid (tail.take (length.val - 2)) <;>
            simpa [finish, agrees, nonzero, enough, present, ← flagValue, bytes, validity _, accepted,
              core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, lift]
              using (finish_correct valid validity length low high descriptors)
        · simp [agrees, nonzero, enough, present, ← flagValue, spec_ok]
      · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, spec_ok, agrees, nonzero, enough, ← countValue, ← payload]

#print axioms finish_correct
#print axioms parse_correct

end ProductionFormatFrame
