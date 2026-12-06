import ProductionWired

open Aeneas Aeneas.Std Result WP wired_mbus_link_layer

namespace ProductionWiredChecksum

def byteSum (bytes : List U8) : Nat :=
  (bytes.map UScalar.val).sum

def specifiedOutcome (bytes : List U8) : core.result.Result Unit m_bus_core.FrameError :=
  if h : bytes.length < 2 then .Err .LengthShort
  else
    let index := bytes.length - 2
    let expected := bytes[index]'(by dsimp [index]; omega)
    let actual := U8.ofNatCore (byteSum (bytes.take index) % 256) (Nat.mod_lt _ (by decide))
    if expected = actual then .Ok () else .Err (.WrongChecksum expected actual)

def SliceFold : Prop :=
  ∀ (callback : core.ops.function.FnMut Unit (U8 × U8) U8) (combine : U8 → U8 → U8),
    (∀ acc byte, callback.call_mut () (acc, byte) = ok (combine acc byte, ())) →
    ∀ (iter : core.slice.iter.Iter U8) (initial : U8),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold callback iter initial () =
        ok ((iter.slice.val.drop iter.i).foldl combine initial)

private theorem foldl_wrapping_add (bytes : List U8) (initial : U8) :
    (bytes.foldl core.num.U8.wrapping_add initial).val =
      (initial.val + byteSum bytes) % 256 := by
  induction bytes generalizing initial with
  | nil => simp [byteSum, Nat.mod_eq_of_lt (show initial.val < 256 by scalar_tac)]
  | cons byte bytes ih =>
    simp [List.foldl_cons, ih, byteSum, show U8.size = 256 by simp [U8.size, U8.numBits],
      Nat.mod_add_mod, Nat.add_assoc]

private theorem fold_checksum (fold : SliceFold) (iter : core.slice.iter.Iter U8) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
      validate_checksum.closure.Insts.CoreOpsFunctionFnMutPairU8Shared1U8U8 iter 0#u8 () ⦃ result =>
        result.val = byteSum (iter.slice.val.drop iter.i) % 256 ⦄ := by
  have callback (acc byte : U8) :
      validate_checksum.closure.Insts.CoreOpsFunctionFnMutPairU8Shared1U8U8.call_mut () (acc, byte) =
        ok (core.num.U8.wrapping_add acc byte, ()) := by
    simp [validate_checksum.closure.Insts.CoreOpsFunctionFnMutPairU8Shared1U8U8.call_mut, lift]
  rw [fold _ core.num.U8.wrapping_add callback iter 0#u8]
  simp [foldl_wrapping_add]

theorem validate_checksum_correct (fold : SliceFold) (data : Slice U8) :
    validate_checksum data ⦃ result => result = specifiedOutcome data.val ⦄ := by
  unfold validate_checksum
  step as ⟨checksumIndex, checksumIndex_post⟩
  cases checksumIndex with
  | none =>
    have short : data.val.length < 2 := by simpa using checksumIndex_post
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specifiedOutcome, short]
  | some index =>
    have bounds : index.val < data.val.length := by scalar_tac
    have indexEq : index.val = data.val.length - 2 := by simpa using checksumIndex_post.2.1
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.slice.Slice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get, bounds, Nat.le_of_lt bounds,
      core.slice.Slice.iter]
    step with fold_checksum fold as ⟨actual, actual_post⟩
    have enough : ¬ data.val.length < 2 := by scalar_tac
    have actualEq : actual = U8.ofNatCore (byteSum (data.val.take (data.val.length - 2)) % 256)
        (Nat.mod_lt _ (by decide)) := by
      apply UScalar.eq_of_val_eq
      simpa [indexEq] using actual_post
    subst actual
    simp only [indexEq, specifiedOutcome, dite_eq_right enough]
    split <;> simp_all [spec_ok]

#print axioms validate_checksum_correct

end ProductionWiredChecksum
