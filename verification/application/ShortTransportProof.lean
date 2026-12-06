import ShortTransport
import ShortTransportHeader
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace OmsShortTransport

private def encrypted : m_bus_application_layer.m_bus_core.SecurityMode → Bool
  | .NoEncryption => false
  | _ => true

private theorem mode_flag (byte : U8) :
    m_bus_application_layer.m_bus_core.SecurityMode.from_bits byte
      ⦃ mode => encrypted mode = decide (byte.val % 32 ≠ 0) ⦄ := by
  simp [m_bus_application_layer.m_bus_core.SecurityMode.from_bits, lift]
  generalize heq : byte &&& 31#u8 = masked
  have number : masked.val = byte.val % 32 := by
    rw [← heq]
    simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 5
  rw [← number]
  obtain ⟨⟨n⟩⟩ := masked
  change Fin 256 at n
  fin_cases n <;> exact (spec_ok _).2 rfl

theorem encryption_flag (header : ShortTplHeader) :
    header.is_encrypted ⦃ value => value = decide (header.configuration_field.raw.val / 256 % 32 ≠ 0) ⦄ := by
  unfold ShortTplHeader.is_encrypted m_bus_application_layer.m_bus_core.ConfigurationField.security_mode
  step
  simp [lift]
  apply spec_bind (mode_flag _)
  intro mode flag
  have mask : sm.val &&& 31 = sm.val % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
  simp [UScalar.cast_val_eq, mask] at flag
  simp [sm_post, Nat.shiftRight_eq_div_pow] at flag
  cases mode <;> simpa [encrypted, spec_ok] using flag

#print axioms encryption_flag

end OmsShortTransport
