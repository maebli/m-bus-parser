import ConfigurationModeProof
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_core

namespace Oms501

theorem configurationFromBytes (low high : U8) :
    ConfigurationField.from_bytes low high ⦃ field => field.raw.val = low.val + 256 * high.val ⦄ := by
  unfold ConfigurationField.from_bytes
  apply spec_bind (WireBytes.littleEndianWord low high)
  intro word value
  exact (spec_ok _).2 value

theorem configurationLower (field : ConfigurationField) :
    field.mode_specific_lower ⦃ lower => lower.val = field.raw.val % 256 ⦄ := by
  simp [ConfigurationField.mode_specific_lower, lift, spec_ok, UScalar.cast_val_eq,
    show field.raw.val &&& 255 = field.raw.val % 256 from Nat.and_two_pow_sub_one_eq_mod _ 8]

theorem configurationUpper (field : ConfigurationField) :
    field.mode_specific_upper ⦃ upper => upper.val = field.raw.val / 8192 ⦄ := by
  unfold ConfigurationField.mode_specific_upper
  step
  simp [lift, spec_ok, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow] at *
  rw [show i.val &&& 7 = i.val % 8 from Nat.and_two_pow_sub_one_eq_mod _ 3]
  have : field.raw.val < 65536 := by scalar_tac
  omega

#print axioms configurationFromBytes
#print axioms configurationLower
#print axioms configurationUpper

end Oms501
