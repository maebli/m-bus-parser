import ProductionWiredFieldExtent
import ProductionFloatWireProof

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionWiredReal32Extent

def observed (bytes : List U8) (order : Bool) : core.result.Result Data DataRecordError :=
  match bytes with
  | a :: b :: c :: d :: _ => .Ok ⟨some (.Number (ProductionFloatRecord.widened order a b c d)), 4#usize⟩
  | _ => .Err .InsufficientData

theorem exact_field (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .Real32Bit input order = ok (observed input.val order) := by
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, observed, Slice.len, wire]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 < 4 := by omega
  have bits := ProductionFloatRecord.bit_cast order a b c d
  cases order <;> simpa [enough, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, wire,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.array.TryFromArrayCopySlice.try_from, core.f32.F32.from_be_bytes, core.f32.F32.from_le_bytes,
    F64.Insts.CoreConvertFromF32.from, ProductionFloatRecord.widened, Array.make] using
      congrArg (fun bits => ok (.Ok ⟨some (.Number (Float32.ofBits bits).toFloat), 4#usize⟩ : core.result.Result Data DataRecordError)) bits

theorem outcome (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .Real32Bit input order ⦃ result =>
      if input.val.length < 4 then result = .Err .InsufficientData
      else ∃ field, result = .Ok field ∧ field.size.val = 4 ⦄ := by
  rw [exact_field, spec_ok]
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> simp [observed]

theorem extent : ProductionWiredFieldExtent.CodingExtent .Real32Bit := by
  intro input order
  apply spec_mono (outcome input order)
  intro result returned
  by_cases short : input.val.length < 4
  · simp [short] at returned
    subst result
    trivial
  · simp [short] at returned
    obtain ⟨field, rfl, size⟩ := returned
    simpa [ProductionWiredFieldExtent.FieldExtent, size] using Nat.le_of_not_gt short

#print axioms exact_field
#print axioms outcome
#print axioms extent

end ProductionWiredReal32Extent
