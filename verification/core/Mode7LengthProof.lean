import Mode7Length

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption

namespace Mode7LengthProof

def blockCount (configuration : ConfigurationField) : Nat :=
  configuration.raw.val / 16 % 16

def encryptedSize (configuration : ConfigurationField) (payload : Nat) : Nat :=
  if blockCount configuration = 15 then payload else 16 * blockCount configuration

def agrees (configuration : ConfigurationField) (payload : Nat) :
    core.result.Result Usize DecryptionError → Prop
  | .Ok length =>
    length.val = encryptedSize configuration payload ∧ length.val ≤ payload ∧ length.val % 16 = 0
  | .Err error =>
    error = .InvalidDataLength ∧
      (payload < encryptedSize configuration payload ∨ encryptedSize configuration payload % 16 ≠ 0)

private theorem selectedLength (blocks : U16) (payload : Usize) (bounded : blocks.val < 16) :
    (match blocks with
      | 15#uscalar => ok payload
      | _ => core.convert.num.FromUsizeU16.from blocks * 16#usize)
      ⦃ length => length.val = if blocks.val = 15 then payload.val else 16 * blocks.val ⦄ := by
  split
  · change ok payload ⦃ length => length.val = if (15 : Nat) = 15 then payload.val else 16 * 15 ⦄
    simp
  · rename_i _ different
    have notFifteen : blocks.val ≠ 15 := by
      intro equal
      apply different
      exact UScalar.eq_of_val_eq equal
    step
    have converted := core.convert.num.FromUsizeU16.from_val_eq blocks
    simp [notFifteen, length_post, converted, Nat.mul_comm]

theorem encrypted_length_correct (configuration : ConfigurationField) (payload : Usize) :
    mode7.encrypted_length configuration payload ⦃ result => agrees configuration payload.val result ⦄ := by
  unfold mode7.encrypted_length
  simp only [ConfigurationField.impl.raw]
  step
  simp [lift]
  have count : (i &&& 15#u16).val = blockCount configuration := by
    simp [blockCount, i_post, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod _ 4]
  have bounded : (i &&& 15#u16).val < 16 := by
    rw [count]
    exact Nat.mod_lt _ (by decide)
  refine spec_bind (selectedLength _ payload bounded) ?_
  intro length length_eq
  have sizeEq : length.val = encryptedSize configuration payload.val := by
    simpa only [count, encryptedSize] using length_eq
  split
  · rename_i tooLong
    exact (spec_ok _).2 ⟨rfl, Or.inl (sizeEq ▸ tooLong)⟩
  · rename_i fits
    have within := Nat.le_of_not_lt fits
    step
    split
    · rename_i aligned
      exact (spec_ok _).2 ⟨sizeEq, within, by simpa [i2_post] using aligned⟩
    · rename_i unaligned
      exact (spec_ok _).2 ⟨rfl, Or.inr (by simpa [i2_post, sizeEq] using unaligned)⟩

#print axioms encrypted_length_correct

end Mode7LengthProof
