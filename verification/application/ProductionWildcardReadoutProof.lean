import VifMetadataPath

open Aeneas Aeneas.Std Result m_bus_application_layer
open m_bus_application_layer.value_information

namespace ProductionWildcardReadout

private def head (label : ValueLabel) : VifInfo :=
  { VifInfo.EMPTY with labels := Array.to_slice (Array.make 1#usize [label]) }

private def emptyChain := Array.to_slice (Std.Array.empty U8)

theorem wildcard (extended : Bool) (first second : Option U8)
    (ext : Option ValueInformationFieldExtensions) :
    let field : ValueInformationField := ⟨if extended then 0xFE#u8 else 0x7E#u8⟩
    let classify := ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from field
    classify = ok .AnyValueInformationField ∧
    head_vif_info field first second = ok (.Ok (head .AnyValueInformationField)) ∧
    (do let coding ← classify; orthogonal_chain coding ext) = ok (ext.getD emptyChain) := by
  dsimp only
  have family : ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from
      ⟨if extended then 0xFE#u8 else 0x7E#u8⟩ = ok .AnyValueInformationField := by
    cases extended <;> rfl
  refine ⟨family, ?_, ?_⟩
  · simp only [head_vif_info, family, bind_ok, proof_nonprimary_vif, lift, head]
  · rw [family, bind_ok]
    cases ext <;> simp [orthogonal_chain, lift, emptyChain, core.option.Option.unwrap_or]

theorem manufacturer (extended : Bool) (first second : Option U8)
    (ext : Option ValueInformationFieldExtensions) :
    let field : ValueInformationField := ⟨if extended then 0xFF#u8 else 0x7F#u8⟩
    let classify := ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from field
    classify = ok .ManufacturerSpecific ∧
    head_vif_info field first second = ok (.Ok (head .ManufacturerSpecific)) ∧
    (do let coding ← classify; orthogonal_chain coding ext) = ok emptyChain := by
  dsimp only
  have family : ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from
      ⟨if extended then 0xFF#u8 else 0x7F#u8⟩ = ok .ManufacturerSpecific := by
    cases extended <;> rfl
  refine ⟨family, ?_, ?_⟩
  · simp only [head_vif_info, family, bind_ok, proof_nonprimary_vif, lift, head]
  · rw [family, bind_ok]
    cases ext <;> simp [orthogonal_chain, lift, emptyChain, core.option.Option.unwrap_or]

#print axioms wildcard
#print axioms manufacturer

end ProductionWildcardReadout
