import FieldEncoding

open Aeneas Aeneas.Std Result
open m_bus_application_layer m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data

namespace ProductionFieldEncoding

def fixedWidth : DataFieldCoding → Option Usize
  | .Integer8Bit => some 1#usize
  | .Integer16Bit => some 2#usize
  | .Integer24Bit => some 3#usize
  | .Integer32Bit => some 4#usize
  | .Integer48Bit => some 6#usize
  | .Integer64Bit => some 8#usize
  | _ => none

def FloatConversion : Prop :=
  ∀ value, proof_unsigned_integer_float value = ok value.val.toUInt64.toFloat

theorem fixed_width (coding : DataFieldCoding) : coding.fixed_integer_width = ok (fixedWidth coding) := by
  cases coding <;> rfl

theorem parse_signed (coding : DataFieldCoding) (input : Slice U8) (msbFirst : Bool) :
    (do
      let encoding ← IntegerEncoding.new msbFirst false
      coding.parse_with_encoding input encoding) = coding.parse_with_order input msbFirst := by
  cases msbFirst <;> simp [IntegerEncoding.new, DataFieldCoding.parse_with_encoding]

theorem parse_unsigned_noninteger (coding : DataFieldCoding) (input : Slice U8)
    (msbFirst : Bool) (noninteger : fixedWidth coding = none) :
    (do
      let encoding ← IntegerEncoding.new msbFirst true
      coding.parse_with_encoding input encoding) = coding.parse_with_order input msbFirst := by
  cases msbFirst <;> simp [IntegerEncoding.new, DataFieldCoding.parse_with_encoding, fixed_width,
    noninteger]

theorem parse_unsigned (cast : FloatConversion) (coding : DataFieldCoding)
    (input : Slice U8) (msbFirst : Bool) (width : Usize)
    (size : fixedWidth coding = some width) (read : core.result.Result U64 DataRecordError)
    (outcome : read_unsigned_integer input width msbFirst = ok read) :
    (do
      let encoding ← IntegerEncoding.new msbFirst true
      coding.parse_with_encoding input encoding) = ok (match read with
      | .Err error => .Err error
      | .Ok value => .Ok ⟨some (.Number value.val.toUInt64.toFloat), width⟩) := by
  cases msbFirst <;> cases read <;>
    simp [IntegerEncoding.new, DataFieldCoding.parse_with_encoding, bind_tc_ok,
      fixed_width, size, outcome, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  all_goals rw [cast]; simp

#print axioms parse_signed
#print axioms parse_unsigned

end ProductionFieldEncoding
