import TrustedProductionFieldSizeConditional

open Aeneas Aeneas.Std Result WP m_bus_application_layer.data_information

namespace TrustedProductionFieldSize

theorem option_residual_correct (T : Type _) (residual : Option Never) :
    m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      T residual = ok none := by
  simp [m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    m_bus_application_layer.core.intrinsics.assume, TrustedRustStdModel.assume,
    TrustedRustStdModel.option_never_discriminant_zero]

theorem size_correct (coding : DataFieldCoding) (input : Slice U8) :
    coding.data_size input ⦃ out => out.map UScalar.val = ProductionFieldSize.declaredSize coding input.val ⦄ :=
  ProductionFieldSize.size_correct coding input fun _ => ⟨rfl, option_residual_correct Usize none⟩

#print axioms option_residual_correct
#print axioms size_correct

end TrustedProductionFieldSize
