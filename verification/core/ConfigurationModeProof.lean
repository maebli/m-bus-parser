import Configuration
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_core

namespace Oms501

deriving instance DecidableEq for SecurityMode

def modeAgrees (number : Nat) (mode : SecurityMode) : Prop :=
  (∃ bits, mode.to_bits = ok bits ∧ bits.val = number) ∧
  (number = 0 → mode = .NoEncryption) ∧
  (number = 5 → mode = .AesCbc128IvNonZero) ∧
  (number = 7 → mode = .AesCbc128IvZero) ∧
  (number = 10 → mode = .AesCcm128) ∧
  (number = 13 → mode = .SpecificUsage13)

private def modeByte (n : Fin 32) : U8 :=
  ⟨⟨n.val, by have := n.isLt; change n.val < 256; omega⟩⟩

private theorem decodeMode (byte : U8) :
    ∃ mode, SecurityMode.from_bits byte = ok mode ∧ modeAgrees (byte.val % 32) mode := by
  simp [SecurityMode.from_bits, lift]
  generalize heq : byte &&& 31#u8 = masked
  have num : masked.val = byte.val % 32 := by
    rw [← heq]
    simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 5
  rw [← num]
  have bound : masked.val < 32 := by omega
  let index : Fin 32 := ⟨masked.val, bound⟩
  have maskedEq : masked = modeByte index := rfl
  rw [maskedEq]
  generalize index = n
  fin_cases n <;> refine ⟨_, rfl, ⟨_, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem configurationMode (field : ConfigurationField) :
    field.security_mode ⦃ mode => modeAgrees (field.raw.val / 256 % 32) mode ⦄ := by
  unfold ConfigurationField.security_mode
  step
  simp [lift]
  obtain ⟨mode, decoded, agrees⟩ := decodeMode (UScalar.cast .U8 (i &&& 31#u16))
  rw [decoded]
  simp only [spec_ok]
  have mask : i.val &&& 31 = i.val % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
  simp [UScalar.cast_val_eq, mask] at agrees
  simpa [i_post, Nat.shiftRight_eq_div_pow] using agrees

#print axioms configurationMode

end Oms501
