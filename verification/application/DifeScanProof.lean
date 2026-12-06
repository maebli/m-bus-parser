import ProductionDif
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

noncomputable section
namespace ProductionDifeScan

abbrev Next :=
  DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.next

def SliceFirst : Prop := ∀ bytes : Slice U8, core.slice.Slice.split_first bytes
  ⦃ result => match result with
    | none => bytes.val = []
    | some (byte, tail) => bytes.val = byte :: tail.val ⦄

def EmptyResidual : Prop :=
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    DataInformationFieldExtension none = ok none

private theorem next_exact (bytes : Slice U8) (first : SliceFirst) (empty : EmptyResidual) :
    Next bytes ⦃ fun (byte, tail) =>
      byte.map (·.data) = bytes.val.head? ∧ tail.val = bytes.val.drop 1 ⦄ := by
  unfold Next DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.next
  apply spec_bind (first bytes)
  rintro (_ | ⟨head, tail⟩) wire
  all_goals
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    try rw [show _ = ok none from empty]
    simp [spec_ok, wire]

abbrev PackedFields := BitVec 64 × BitVec 64 × BitVec 64 × Bool × Nat

def fields (storage tariff device : U64) (extension : Bool) (size : Usize) : PackedFields :=
  (storage.bv, tariff.bv, device.bv, extension, size.val)

def packedStep (byte : U8) (position : Nat) (previous : PackedFields) : PackedFields :=
  let (storage, tariff, device, _, size) := previous
  (storage ||| ((byte.bv.extractLsb' 0 4).zeroExtend 64 <<< (position * 4 + 1)),
   tariff ||| ((byte.bv.extractLsb' 4 2).zeroExtend 64 <<< (position * 2)),
   device ||| ((byte.bv.extractLsb' 6 1).zeroExtend 64 <<< position),
   decide (128 ≤ byte.val), size + 1)

def scan : List U8 → Nat → PackedFields → core.result.Result PackedFields DataInformationError
  | [], _, state => .Ok state
  | byte :: tail, position, state =>
    if 10 ≤ position then .Err .DataTooLong
    else scan tail (position + 1) (packedStep byte position state)

def observed : core.result.Result (U64 × U64 × U64 × Bool × Usize) DataInformationError →
    core.result.Result PackedFields DataInformationError
  | .Err err => .Err err
  | .Ok (storage, tariff, device, extension, size) => .Ok (fields storage tariff device extension size)

private theorem storage_digits (byte : U8) :
    (core.convert.num.FromU64U8.from (byte &&& 15#u8)).bv =
      (byte.bv.extractLsb' 0 4).zeroExtend 64 := by
  change (byte.bv &&& 15#8).zeroExtend 64 = _
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

private theorem tariff_digits (byte : U8) :
    (byte &&& 48#u8) >>> 4#i32 =
      ok (⟨(byte.bv.extractLsb' 4 2).zeroExtend 8⟩ : U8) := by
  change ok (⟨(byte.bv &&& 48#8) >>> 4⟩ : U8) = _
  congr 2
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

private theorem device_digits (byte : U8) :
    (byte &&& 64#u8) >>> 6#i32 =
      ok (⟨(byte.bv.extractLsb' 6 1).zeroExtend 8⟩ : U8) := by
  change ok (⟨(byte.bv &&& 64#8) >>> 6⟩ : U8) = _
  congr 2
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

theorem extension_bit (byte : U8) :
    (byte &&& 128#u8 != 0#u8) = decide (128 ≤ byte.val) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

set_option maxHeartbeats 3000000 in
theorem scan_exact (first : SliceFirst) (empty : EmptyResidual)
    (bytes : Slice U8) (storage tariff device : U64) (extension : Bool)
    (size tariffIndex position : Usize)
    (sizeExact : size.val = position.val + 1) (tariffExact : tariffIndex.val = position.val * 2)
    (remaining : List U8) (wire : bytes.val = remaining) :
    proof_dife_accumulate bytes storage tariff device extension size tariffIndex position
      ⦃ result => observed result = scan remaining position.val (fields storage tariff device extension size) ⦄ := by
  induction remaining generalizing bytes storage tariff device extension size tariffIndex position with
  | nil =>
    rw [proof_dife_accumulate.eq_1]
    apply spec_bind (next_exact bytes first empty)
    rintro ⟨(_ | byte), tail⟩ ⟨head, rest⟩
    · simp [scan, observed, spec_ok]
    · simp [wire] at head
  | cons byte rest ih =>
    rw [proof_dife_accumulate.eq_1]
    apply spec_bind (next_exact bytes first empty)
    rintro ⟨(_ | firstByte), tail⟩ ⟨head, suffix⟩
    · simp [wire] at head
    have raw : firstByte.data = byte := by simpa [wire] using head
    have remaining : tail.val = rest := by simpa [wire] using suffix
    by_cases full : 10 ≤ position.val
    · have tooLong : 10 < size.val := by omega
      simp [MAXIMUM_DATA_INFORMATION_EXTENSIONS, tooLong, full, scan, observed, spec_ok]
    have within : ¬ 10#usize < size := by
      change ¬ 10 < size.val
      omega
    simp only [MAXIMUM_DATA_INFORMATION_EXTENSIONS, within, ite_false, lift, bind_ok,
      tariff_digits, device_digits, scan, full]
    subst byte
    step as ⟨storageBase, storageBaseVal⟩
    step as ⟨storageShift, storageShiftVal⟩
    step as ⟨storageDigit, _, storageBits⟩
    step as ⟨tariffDigit, _, tariffBits⟩
    step as ⟨nextTariff, nextTariffVal⟩
    step as ⟨deviceDigit, _, deviceBits⟩
    step as ⟨nextSize, nextSizeVal⟩
    step as ⟨nextPos, nextPosVal⟩
    apply spec_mono (ih tail _ _ _ _ nextSize nextTariff nextPos (by omega) (by omega) remaining)
    intro result agrees
    rw [agrees]
    have digits := storageBits.trans (by rw [storage_digits, storageShiftVal, storageBaseVal])
    simp [fields, packedStep, nextPosVal, digits, tariffBits, deviceBits,
      tariffExact, extension_bit, nextSizeVal]

#print axioms scan_exact

end ProductionDifeScan
