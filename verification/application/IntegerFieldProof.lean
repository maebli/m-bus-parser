import FieldDecodeInteger

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

def fixedBinaryWidth : DataFieldCoding → Option Usize
  | .Integer8Bit => some 1#usize
  | .Integer16Bit => some 2#usize
  | .Integer24Bit => some 3#usize
  | .Integer32Bit => some 4#usize
  | .Integer48Bit => some 6#usize
  | .Integer64Bit => some 8#usize
  | _ => none

noncomputable def expectedInteger (wire : List U8) (width : Usize) : Result (core.result.Result Data DataRecordError) :=
  if wire.length < width.val then ok (.Err .InsufficientData)
  else do
    let signedValue := BinaryField.mathematicalValue (wire.take (min width.val 8))
    let converted ← integer_as_float ⟨BitVec.ofInt 64 signedValue⟩
    let value := if 8 < width.val then DataType.LossyNumber converted else .Number converted
    ok (.Ok ⟨some value, width⟩)

theorem integer_conversion (data : Slice U8) (size : Usize) :
    integer_to_value_internal data size = expectedInteger data.val size := by
  have checked := BinaryField.binary_integer_correct data size
  cases parsed : binary_integer data size with
  | vis effect continuation => simp [parsed] at checked
  | div => simp [parsed] at checked
  | ret result =>
    rw [parsed] at checked
    cases result with
    | Err error =>
      cases error <;> simp [spec_ok, BinaryField.outcome] at checked
      simp [integer_to_value_internal, expectedInteger, parsed, checked, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok pair =>
      obtain ⟨integer, width⟩ := pair
      obtain ⟨fits, exactSize, value⟩ := (spec_ok _).mp checked
      have sameSize : width = size := UScalar.eq_of_val_eq exactSize
      subst width
      have sameInteger : (⟨BitVec.ofInt 64 (BinaryField.mathematicalValue
          (data.val.take (min size.val 8)))⟩ : I64) = integer := by
        rw [← value]
        cases integer
        simp [IScalar.val]
      simp [integer_to_value_internal, expectedInteger, Nat.not_lt_of_ge fits, sameInteger,
        parsed, core.result.Result.Insts.CoreOpsTry.branch]
      split <;> simp_all

#print axioms integer_conversion

theorem fixedBinaryValue (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (size : Usize) (width : fixedBinaryWidth coding = some size) :
    DataFieldCoding.parse coding input header = expectedInteger input.val size := by
  cases coding <;> simp [fixedBinaryWidth] at width
  all_goals subst size
  all_goals exact integer_conversion _ _

#print axioms fixedBinaryValue

theorem fixedBinaryTruncated (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (size : Usize) (width : fixedBinaryWidth coding = some size) (short : input.val.length < size.val) :
    DataFieldCoding.parse coding input header ⦃ outcome => outcome = .Err .InsufficientData ⦄ := by
  simp [fixedBinaryValue coding input header size width, expectedInteger, short, spec_ok]

theorem fixedBinarySuccessSize (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (size : Usize) (decoded : Data) (width : fixedBinaryWidth coding = some size)
    (accepted : DataFieldCoding.parse coding input header = ok (.Ok decoded)) :
    decoded.size = size := by
  rw [fixedBinaryValue coding input header size width] at accepted
  unfold expectedInteger at accepted
  split at accepted
  · simp at accepted
  · cases castResult : integer_as_float
        ⟨BitVec.ofInt 64 (BinaryField.mathematicalValue (input.val.take (min size.val 8)))⟩ with
    | ret value =>
      simp [castResult] at accepted
      exact (congrArg Data.size accepted).symm
    | vis effect continuation => simp [castResult] at accepted
    | div => simp [castResult] at accepted

#print axioms fixedBinarySuccessSize

end FieldDecode

namespace LegacyIntegerOrder

def volumeBytes (mode2 : Bool) : List U8 :=
  if mode2 then [0#u8, 0x31#u8, 0x15#u8] else [0x15#u8, 0x31#u8, 0#u8]

theorem volume_field (mode2 : Bool) (input : Slice U8) (header : Option LongTplHeader) (tail : List U8)
    (wire : input.val = volumeBytes mode2 ++ tail) :
    DataFieldCoding.Integer24Bit.parse input header = (do
      let number ← integer_as_float (if mode2 then 1388800#i64 else 12565#i64)
      ok (.Ok ⟨some (.Number number), 3#usize⟩)) := by
  rw [FieldDecode.fixedBinaryValue .Integer24Bit input header 3#usize rfl]
  cases mode2 <;> simp [FieldDecode.expectedInteger, wire, volumeBytes, BinaryField.mathematicalValue,
    BinaryField.magnitude]
  all_goals rfl

#print axioms volume_field

end LegacyIntegerOrder
