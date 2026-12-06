import ProductionVariableFieldSyntaxProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionFieldExtras

def realValue (wire : List U8) (order : Bool) : core.result.Result Data DataRecordError :=
  match wire with
  | a :: b :: c :: d :: _ =>
    let bytes := Array.make 4#usize [a, b, c, d]
    let word := if order then Aeneas.Std.core.num.U32.from_be_bytes bytes
      else Aeneas.Std.core.num.U32.from_le_bytes bytes
    .Ok ⟨some (.Number (Float32.ofBits word.val.toUInt32).toFloat), 4#usize⟩
  | _ => .Err .InsufficientData

theorem real32 (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .Real32Bit input order = ok (realValue input.val order) := by
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, realValue, Slice.len, wire]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 < 4 := by omega
  cases order <;> simp [enough, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, wire,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.array.TryFromArrayCopySlice.try_from, Array.make, core.f32.F32.from_be_bytes,
    core.f32.F32.from_le_bytes, F64.Insts.CoreConvertFromF32.from]

def specialResult (input : Slice U8) : SpecialFunctions → core.result.Result Data DataRecordError
  | .ManufacturerSpecific | .MoreRecordsFollow => .Ok ⟨some (.ManufacturerSpecific input), input.len⟩
  | .IdleFiller | .GlobalReadoutRequest => .Ok ⟨none, 0#usize⟩
  | .Reserved => .Err (.DataInformationError .InvalidValueInformation)

theorem special (input : Slice U8) (kind : SpecialFunctions) (order : Bool) :
    DataFieldCoding.parse_with_order (.SpecialFunctions kind) input order = ok (specialResult input kind) := by
  cases kind <;> rfl

#print axioms real32
#print axioms special

end ProductionFieldExtras
