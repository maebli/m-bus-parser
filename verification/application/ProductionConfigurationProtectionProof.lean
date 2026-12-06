import RootConfiguration
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_core

namespace RootRecordSelection

def encrypted (field : ConfigurationField) : Bool :=
  let mode := field.raw.val / 256 % 32
  decide (mode ≠ 0 ∧ (mode ≠ 5 ∨ field.raw.val % 256 / 16 ≠ 0))

private def byMode (blocks : Bool) : SecurityMode → Bool
  | .NoEncryption => false
  | .AesCbc128IvNonZero => blocks
  | _ => true

private def modeByte (n : Fin 32) : U8 :=
  ⟨⟨n.val, by have := n.isLt; change n.val < 256; omega⟩⟩

private theorem mode_exact (byte : U8) (blocks : Bool) :
    ∃ mode, SecurityMode.from_bits byte = ok mode ∧
      byMode blocks mode = decide (byte.val % 32 ≠ 0 ∧ (byte.val % 32 ≠ 5 ∨ blocks = true)) := by
  simp only [SecurityMode.from_bits, lift, bind_ok]
  generalize heq : byte &&& 31#u8 = masked
  have number : masked.val = byte.val % 32 := by
    rw [← heq]
    simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 5
  rw [← number]
  have bound : masked.val < 32 := by omega
  let bits : Fin 32 := ⟨masked.val, bound⟩
  have eq : masked = modeByte bits := rfl
  rw [eq]
  generalize bits = bits'
  fin_cases bits' <;> cases blocks <;> exact ⟨_, rfl, rfl⟩

theorem configuration_exact (field : ConfigurationField) :
    field.is_encrypted = ok (encrypted field) := by
  have result : field.is_encrypted ⦃ b => b = encrypted field ⦄ := by
    unfold ConfigurationField.is_encrypted ConfigurationField.security_mode
    step as ⟨shifted, shifted_spec⟩
    simp only [lift, bind_ok]
    let blocks := decide (field.raw.val % 256 / 16 ≠ 0)
    obtain ⟨mode, returned, correct⟩ := mode_exact (UScalar.cast .U8 (shifted &&& 31#u16)) blocks
    rw [returned, bind_ok]
    have code : (UScalar.cast .U8 (shifted &&& 31#u16)).val % 32 = field.raw.val / 256 % 32 := by
      simp [UScalar.cast_val_eq, shifted_spec, Nat.shiftRight_eq_div_pow]
      rw [show field.raw.val / 256 &&& 31 = field.raw.val / 256 % 32 from Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.mod_mod]
    rw [code] at correct
    have finish : byMode blocks mode = encrypted field := by simpa [blocks, encrypted] using correct
    cases mode <;> try exact (spec_ok _).2 finish
    change (do
      let lower ← field.mode_specific_lower
      let shiftedLower ← lower >>> 4#i32
      ok (shiftedLower != 0#u8)) ⦃ b => b = encrypted field ⦄
    unfold ConfigurationField.mode_specific_lower
    simp only [lift, bind_ok]
    step as ⟨lower, lower_spec⟩
    rw [← finish]
    have lowerValue : lower.val = field.raw.val % 256 / 16 := by
      simpa [Nat.shiftRight_eq_div_pow, UScalar.cast_val_eq, show field.raw.val &&& 255 = field.raw.val % 256 from Nat.and_two_pow_sub_one_eq_mod _ 8] using lower_spec
    change (lower != 0#u8) = decide (field.raw.val % 256 / 16 ≠ 0)
    rw [← lowerValue]
    by_cases zero : lower = 0#u8
    · simp [zero]
    · have nonzero : lower.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp [zero, nonzero]
  cases h : field.is_encrypted with
  | div => simp [h] at result
  | vis _ _ => simp [h] at result
  | ret b => simpa [h] using result

#print axioms configuration_exact

end RootRecordSelection
