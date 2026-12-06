import RecordSizeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

namespace RecordRecovery

def expected (size : Option Nat) (header available : Nat) : Nat :=
  match size with
  | none => available
  | some field => if 0 < header + field ∧ header + field ≤ available then header + field else available

set_option maxHeartbeats 800000 in
theorem failed_size_correct (coding : DataFieldCoding) (rest : Slice U8) (header available : Usize) :
    data_record.failed_record_size coding rest header available ⦃ used =>
      used.val = expected (RecordSize.declaredSize coding rest.val) header.val available.val ⦄ := by
  unfold data_record.failed_record_size
  apply spec_bind (RecordSize.size_correct coding rest)
  intro size actual
  rw [← actual]
  cases size with
  | none => exact (spec_ok _).2 rfl
  | some field =>
    have sum := Usize.checked_add_bv_spec header field
    simp only [lift, Option.map_some, expected]
    cases added : Usize.checked_add header field with
    | none =>
      rw [added] at sum
      have bound : available.val ≤ Usize.max := by scalar_tac
      have large : ¬(0 < header.val + field.val ∧ header.val + field.val ≤ available.val) := by omega
      rw [ite_eq_right large]
      simp [spec_ok]
    | some total =>
      rw [added] at sum
      obtain ⟨_, value, _⟩ := sum
      simp [value]
      split_ifs <;> simp_all [spec_ok]

theorem expected_bounds (size : Option Nat) (header available : Nat) :
    expected size header available ≤ available ∧
      (0 < available → 0 < expected size header available) := by
  unfold expected
  split
  · simp
  · split <;> omega

theorem progress (coding : DataFieldCoding) (rest : Slice U8) (header available : Usize) :
    data_record.failed_record_size coding rest header available ⦃ used =>
      used.val ≤ available.val ∧ (0 < available.val → 0 < used.val) ⦄ := by
  apply spec_mono (failed_size_correct coding rest header available)
  intro used exactSize
  rw [exactSize]
  apply expected_bounds

#print axioms failed_size_correct
#print axioms progress

end RecordRecovery
