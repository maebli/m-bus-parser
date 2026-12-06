import ProductionSensorTableProof

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.value_information

namespace ProductionSensorTable

private theorem val_literal (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := rfl

private theorem mask_literal (bits : BitVec 8) :
    (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
theorem legacy_nested (selector : Option U8) :
    nested_main_vife_info selector ⦃ Agrees (legacyRow (selectorCode selector)) ⦄ := by
  cases selector with
  | none =>
    simp [nested_main_vife_info, core.option.Option.map, lift, bind_ok, spec_ok, Agrees, selectorCode,
      legacyRow, VifInfo.EMPTY, Array.make, Array.val_to_slice, Std.Array.empty]
  | some byte =>
    obtain ⟨⟨raw⟩⟩ := byte
    change Fin 256 at raw
    fin_cases raw
    all_goals
      simp +decide [nested_main_vife_info, core.option.Option.map,
        nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8,
        nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8.call_once, mask_literal, val_literal,
        lift, bind_ok, spec_ok, Agrees, selectorCode, legacyRow, VifInfo.EMPTY,
        Array.make, Array.val_to_slice, Std.Array.empty]

theorem legacy_main (first : U8) (bits : first.val % 128 = 125) (selector : Option U8) :
    proof_main_head (some first) selector ⦃ result =>
      match result with
      | .Ok row => Agrees (legacyRow (selectorCode selector)) row
      | .Err _ => False ⦄ :=
  main_nested first bits selector _ (legacy_nested selector)

#print axioms legacy_nested
#print axioms legacy_main

end ProductionSensorTable
