import RawHeaderOnIterator

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.data_information

namespace ProductionDifeLength

theorem dife_len_exact : ProductionRawHeader.ExactSizeLen := by
  intro extensions length hint
  have correct := ProductionRawHeader.dif_hint extensions
  rw [correct] at hint
  have exactLength : Slice.len extensions = length := congrArg Prod.fst (Result.ok_injective hint)
  simp [ProductionRawHeader.difLen, proof_dife_len,
    DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.size_hint,
    massert, exactLength]

#print axioms dife_len_exact

end ProductionDifeLength
