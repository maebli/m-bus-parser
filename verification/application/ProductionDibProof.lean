import ProductionDib
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

namespace ProductionDib

noncomputable abbrev parse := DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from

private abbrev predicate :=
  TryFromDataInformationBlockSharedASliceU8DataInformationError.try_from.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0U8Bool

def continued (byte : U8) : Bool := decide (128 ≤ byte.val)

theorem predicate_correct (byte : U8) :
    predicate.call_mut () byte = ok (continued byte, ()) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> simp only [TryFromDataInformationBlockSharedASliceU8DataInformationError.try_from.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0U8Bool.call_mut, lift, bind_ok] <;> rfl

theorem flag_correct (byte : U8) : DataInformationField.has_extension ⟨byte⟩ = ok (continued byte) := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> simp only [DataInformationField.has_extension, lift, bind_ok] <;> rfl

def CountLaw : Prop := ∀ (data : Slice U8) (p : U8 → Bool),
  (∀ byte, predicate.call_mut () byte = ok (p byte, ())) →
  m_bus_application_layer.core.iter.traits.iterator.Iterator.count.default
    (m_bus_application_layer.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter U8) predicate) ⟨⟨data, 0⟩, false, ()⟩
    ⦃ n => n.val = (data.val.takeWhile p).length ⦄

def splitAgrees (bytes : List U8) : Option (U8 × Slice U8) → Prop
  | none => bytes = []
  | some (head, tail) => bytes = head :: tail.val

def headerAgrees (limit : Nat) (bytes : List U8)
    (result : core.result.Result DataInformationBlock DataInformationError) : Prop :=
  match bytes with
  | [] => result = .Err .NoData
  | head :: tail =>
    if !continued head then result = .Ok ⟨⟨head⟩, none⟩
    else
      let width := (tail.takeWhile continued).length + 1
      if limit < width then result = .Err .DataTooLong
      else if tail.length < width then result = .Err .DataTooShort
      else match result with
        | .Ok ⟨field, some ext⟩ => field.data = head ∧ ext.val = tail.take width
        | _ => False

set_option maxHeartbeats 1000000 in
theorem header_correct (data : Slice U8)
    (splitFirst : m_bus_application_layer.core.slice.Slice.split_first data ⦃ splitAgrees data.val ⦄)
    (counted : CountLaw) : parse data ⦃ headerAgrees 10 data.val ⦄ := by
  unfold parse DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  apply spec_bind splitFirst
  rintro (_ | ⟨first, tail⟩) wire
  · change data.val = [] at wire
    simp [wire, headerAgrees, spec_ok]
  change data.val = first :: tail.val at wire
  dsimp only
  simp only [DataInformationField.Insts.CoreConvertFromU8.from, bind_ok, flag_correct]
  cases flag : continued first
  · simp [wire, headerAgrees, flag, spec_ok]
  simp [flag, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.take_while.trait_default,
    core.iter.traits.iterator.Iterator.take_while.default, bind_ok]
  apply spec_bind (counted tail continued predicate_correct)
  intro n count
  have full := Slice.property data
  rw [wire] at full
  have prefixBound := (List.takeWhile_sublist (l := tail.val) continued).length_le
  have room : n.val + 1 ≤ Usize.max := by simp at full; omega
  step
  by_cases long : 10 ≤ (tail.val.takeWhile continued).length
  all_goals by_cases fits : (tail.val.takeWhile continued).length < tail.val.length
  all_goals
    simp_all [headerAgrees, MAXIMUM_DATA_INFORMATION_EXTENSIONS, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, DataInformationFieldExtensions.new, spec_ok, List.slice, Nat.not_lt.mpr]

theorem rejects_eleventh (data : Slice U8) (head : U8) (tail : List U8)
    (wire : data.val = head :: tail) (extended : continued head = true)
    (tenContinued : 10 ≤ (tail.takeWhile continued).length)
    (splitFirst : m_bus_application_layer.core.slice.Slice.split_first data ⦃ splitAgrees data.val ⦄)
    (counted : CountLaw) : parse data ⦃ result => result = .Err .DataTooLong ⦄ := by
  apply spec_mono (header_correct data splitFirst counted)
  intro result decoded
  simpa [headerAgrees, wire, extended, tenContinued] using decoded

theorem accepts_tenth (data : Slice U8) (head : U8) (tail : List U8)
    (wire : data.val = head :: tail) (extended : continued head = true)
    (nineContinued : (tail.takeWhile continued).length = 9) (hasTerminator : 10 ≤ tail.length)
    (splitFirst : m_bus_application_layer.core.slice.Slice.split_first data ⦃ splitAgrees data.val ⦄)
    (counted : CountLaw) : parse data ⦃ result =>
      ∃ ext : Slice U8, result = .Ok ⟨⟨head⟩, some ext⟩ ∧ ext.val = tail.take 10 ⦄ := by
  apply spec_mono (header_correct data splitFirst counted)
  intro result decoded
  cases result with
  | Err error => simp [headerAgrees, wire, extended, nineContinued, Nat.not_lt.mpr hasTerminator] at decoded
  | Ok block =>
    obtain ⟨⟨first⟩, none | ext⟩ := block
    · simp [headerAgrees, wire, extended, nineContinued, Nat.not_lt.mpr hasTerminator] at decoded
    · simp [headerAgrees, wire, extended, nineContinued, Nat.not_lt.mpr hasTerminator] at decoded
      exact ⟨ext, by rw [decoded.1], decoded.2⟩

#print axioms predicate_correct
#print axioms header_correct
#print axioms accepts_tenth
#print axioms rejects_eleventh

end ProductionDib
