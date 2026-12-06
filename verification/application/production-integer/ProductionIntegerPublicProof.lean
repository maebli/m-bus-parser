import ProductionVariableIntegerOrderProof
import ProductionVariableIntegerBodyProof
import ProductionBcdPublicProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionNarrowInteger

namespace ProductionIntegerPublic

theorem fixed_correct (coding : DataFieldCoding) (input : Slice U8) (width : Usize)
    (header : Option LongTplHeader) (fixed : fixedWidth coding = some width) :
    coding.parse input header ⦃ agrees input.val width.val 0 (ProductionBcd.headerOrder header) ⦄ := by
  rw [ProductionBcd.public_order]
  exact fixed_ordered coding input width _ fixed

theorem variable_correct (input : Slice U8) (header : Option LongTplHeader) (byte : U8)
    (first : input.val.head? = some byte) (low : 224 ≤ byte.val) (high : byte.val ≤ 246) :
    DataFieldCoding.parse .VariableLength input header
      ⦃ agrees input.val (binaryWidth byte) 1 (ProductionBcd.headerOrder header) ⦄ := by
  rw [ProductionBcd.public_order]
  exact variable_ordered input _ byte (fun width => agrees input.val width 1 _)
    (fun width => variable_body input width _) first low high

theorem empty_payload_codings (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .NoData input header = ok (.Ok ⟨none, 0#usize⟩) ∧
    DataFieldCoding.parse .SelectionForReadout input header = ok (.Ok ⟨none, 0#usize⟩) := by
  simp only [ProductionBcd.public_order]
  exact ⟨rfl, rfl⟩

#print axioms fixed_correct
#print axioms variable_correct

end ProductionIntegerPublic
