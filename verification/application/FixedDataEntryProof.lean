import FixedDataIdentificationProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace FixedDataEntry

abbrev SkipBytes := core.iter.adapters.skip.Skip (core.slice.iter.Iter U8)

noncomputable abbrev skipFirst (data : Slice U8) : Result SkipBytes :=
  core.iter.traits.iterator.Iterator.skip.default
    (core.iter.traits.iterator.IteratorSliceIter U8) ⟨data, 0⟩ 1#usize

noncomputable abbrev nextByte (iter : SkipBytes) : Result (Option U8 × SkipBytes) :=
  core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.traits.iterator.IteratorSliceIter U8) iter

structure IteratorContract where
  remaining : SkipBytes → List U8 → Prop
  start (data : Slice U8) : skipFirst data ⦃ iter => remaining iter (data.val.drop 1) ⦄
  next (iter : SkipBytes) (tail : List U8) (rep : remaining iter tail) :
    nextByte iter ⦃ fun (byte, after) => byte = tail.head? ∧ remaining after (tail.drop 1) ⦄

private theorem control (ci : U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) :
    ControlInformation.from ci = ok (.Ok .ResponseWithFixedDataStructure) := by
  rcases legacy with rfl | rfl <;> rfl

set_option maxHeartbeats 1500000 in
theorem truncated_identification (model : IteratorContract)
    (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: tail)
    (short : tail.length < 4) :
    UserDataBlock.parse data strict ⦃ result => result = .Err .InsufficientData ⦄ := by
  have nonAfl : ci ≠ 0x90#u8 := by rcases legacy with rfl | rfl <;> decide
  unfold UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, control ci legacy, nonAfl,
    core.slice.Slice.iter, core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (model.start data)
  intro iter rep
  simp [wire] at rep
  apply spec_bind (model.next iter tail rep)
  rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
  cases tail with
  | nil =>
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
  | cons a tail =>
    simp [core.option.Option.ok_or] at rep ⊢
    apply spec_bind (model.next iter tail rep)
    rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
    cases tail with
    | nil =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
    | cons b tail =>
      simp at rep ⊢
      apply spec_bind (model.next iter tail rep)
      rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
      cases tail with
      | nil =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
      | cons c tail =>
        simp at rep ⊢
        apply spec_bind (model.next iter tail rep)
        rintro ⟨byte, iter⟩ ⟨rfl, _⟩
        have empty : tail = [] := by
          simp at short
          exact List.length_eq_zero_iff.mp (by omega)
        subst tail
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

theorem rejected_identification (model : IteratorContract) (data : Slice U8) (strict : Bool)
    (ci a b c d : U8) (rest : List U8) (error : ApplicationLayerError)
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: a :: b :: c :: d :: rest)
    (rejected : IdentificationNumber.from_bcd_hex_digits (Array.make 4#usize [a, b, c, d]) = ok (.Err error)) :
    UserDataBlock.parse data strict ⦃ result => result = .Err error ⦄ := by
  have nonAfl : ci ≠ 0x90#u8 := by rcases legacy with rfl | rfl <;> decide
  unfold UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, control ci legacy, nonAfl,
    core.slice.Slice.iter, core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (model.start data)
  intro iter rep
  simp [wire] at rep
  apply spec_bind (model.next iter _ rep)
  rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
  simp [core.option.Option.ok_or] at rep ⊢
  apply spec_bind (model.next iter _ rep)
  rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
  simp at rep ⊢
  apply spec_bind (model.next iter _ rep)
  rintro ⟨byte, iter⟩ ⟨rfl, rep⟩
  simp at rep ⊢
  apply spec_bind (model.next iter _ rep)
  rintro ⟨byte, iter⟩ ⟨rfl, _⟩
  simp [rejected,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

private theorem invalid_bcd (digits : Array U8 4#usize) (accumulator : Nat)
    (invalid : MeterIdentification.decimalValue 0 digits.val.reverse = .error accumulator) :
    ∃ partialNumber : U32, partialNumber.val = accumulator ∧
      IdentificationNumber.from_bcd_hex_digits digits =
        ok (.Err (.IdentificationNumberError digits partialNumber)) := by
  have checked := MeterIdentification.identification_correct digits
  rw [invalid] at checked
  unfold IdentificationNumber.from_bcd_hex_digits
  cases decoded : bcd_hex_digits_to_u32 digits with
  | vis effect continuation => simp [decoded] at checked
  | div => simp [decoded] at checked
  | ret result =>
    rw [decoded, spec_ok] at checked
    cases result with
    | Ok number => simp [MeterIdentification.hasValue] at checked
    | Err error =>
      cases error <;> simp [MeterIdentification.hasValue] at checked
      next original partialNumber =>
        obtain ⟨rfl, exactNumber⟩ := checked
        exact ⟨partialNumber, exactNumber.symm, by
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]⟩

theorem invalid_identification (model : IteratorContract) (data : Slice U8) (strict : Bool)
    (ci a b c d : U8) (rest : List U8) (accumulator : Nat)
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: a :: b :: c :: d :: rest)
    (invalid : MeterIdentification.decimalValue 0 [d, c, b, a] = .error accumulator) :
    UserDataBlock.parse data strict ⦃ result =>
      ∃ partialNumber : U32, partialNumber.val = accumulator ∧
        result = .Err (.IdentificationNumberError (Array.make 4#usize [a, b, c, d]) partialNumber) ⦄ := by
  let digits := Array.make 4#usize [a, b, c, d]
  have invalidDigits : MeterIdentification.decimalValue 0 digits.val.reverse = .error accumulator := by
    simpa [digits, Array.make] using invalid
  obtain ⟨partialNumber, exactNumber, rejected⟩ := invalid_bcd digits accumulator invalidDigits
  exact spec_mono (rejected_identification model data strict ci a b c d rest _ legacy wire rejected)
    (fun _ error => ⟨partialNumber, exactNumber, error⟩)

#print axioms truncated_identification
#print axioms invalid_identification

end FixedDataEntry
