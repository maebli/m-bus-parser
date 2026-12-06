import FieldDecodeBcd

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

def fixedBcdDigits : DataFieldCoding → Option Usize
  | .BCD2Digit => some 2#usize
  | .BCD4Digit => some 4#usize
  | .BCD6Digit => some 6#usize
  | .BCD8Digit => some 8#usize
  | .BCDDigit12 => some 12#usize
  | _ => none

def bcdLsbOrder (header : Option LongTplHeader) : Bool :=
  (header.map (·.lsb_order)).getD false

theorem fixedBcdDispatch (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (digits : Usize) (width : fixedBcdDigits coding = some digits) :
    DataFieldCoding.parse coding input header =
      bcd_to_value_internal input digits 1#i32 (bcdLsbOrder header) := by
  cases coding <;> simp [fixedBcdDigits] at width
  all_goals subst digits
  all_goals
    cases header <;> simp [DataFieldCoding.parse, bcd_with_header, bcdLsbOrder, core.option.Option.is_some_and,
      bcd_with_header.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LongTplHeaderBool.call_once]

private theorem fixedBcdWidth (coding : DataFieldCoding) (digits : Usize)
    (width : fixedBcdDigits coding = some digits) : digits.val ≤ 15 ∧ digits.val % 2 = 0 := by
  cases coding <;> simp [fixedBcdDigits] at width
  all_goals subst digits
  all_goals decide

theorem fixedBcdValue (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (digits : Usize) (width : fixedBcdDigits coding = some digits)
    (number : U64 → I32 → F64)
    (convert : ∀ value effectiveSign, bcd_number_to_float value effectiveSign = ok (number value effectiveSign)) :
    DataFieldCoding.parse coding input header
      ⦃ BcdMagnitude.fastAgrees input.val (bcdLsbOrder header) (digits.val / 2) 1 number ⦄ := by
  rw [fixedBcdDispatch coding input header digits width]
  have ⟨short, even⟩ := fixedBcdWidth coding digits width
  exact BcdMagnitude.fast_correct input digits 1#i32 (bcdLsbOrder header) short even (by scalar_tac) number convert

#print axioms fixedBcdDispatch
#print axioms fixedBcdValue

theorem fixedBcdTruncated (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader)
    (digits : Usize) (width : fixedBcdDigits coding = some digits) (short : input.val.length < digits.val / 2) :
    DataFieldCoding.parse coding input header ⦃ result => result = .Err .InsufficientData ⦄ := by
  rw [fixedBcdDispatch coding input header digits width]
  have ⟨small, even⟩ := fixedBcdWidth coding digits width
  have within : ¬ 15#usize < digits := by
    change ¬ 15 < digits.val
    omega
  unfold bcd_to_value_internal
  simp [within, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, even]
  step as ⟨byteCount, exactCount⟩
  have truncated : ¬byteCount.val ≤ input.val.length := by omega
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, truncated,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, spec_ok]

#print axioms fixedBcdTruncated

end FieldDecode
