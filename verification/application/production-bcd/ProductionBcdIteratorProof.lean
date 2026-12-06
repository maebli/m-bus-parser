import ProductionBcdStepProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def NextLaw {I : Type} (iterator : core.iter.traits.iterator.Iterator I U8) (remaining : I → List U8) : Prop :=
  ∀ state, ∃ next, iterator.next state = ok ((remaining state).head?, next) ∧
    remaining next = (remaining state).tail

private theorem tail_exact {I : Type} (iterator : core.iter.traits.iterator.Iterator I U8)
    (remaining : I → List U8) (law : NextLaw iterator remaining) (bytes : List U8)
    (state : I) (view : remaining state = bytes) (value : U64) (negative : Bool) (digits : Nat)
    (bounded : value.val < 100 ^ digits) (short : digits + bytes.length ≤ 9) :
    proof_bcd_tail iterator state value negative ⦃ result =>
      match result.1, appendAll bytes value.val with
      | .Err err, .Err expected => err = expected
      | .Ok (total, sign), .Ok expected => total.val = expected ∧ sign = negative
      | _, _ => False ⦄ := by
  induction bytes generalizing state value digits with
  | nil =>
    obtain ⟨next, runs, _⟩ := law state
    rw [view] at runs
    rw [proof_bcd_tail]
    simp [runs, appendAll, spec_ok]
  | cons byte rest ih =>
    obtain ⟨next, runs, tail⟩ := law state
    rw [view] at runs tail
    have ceiling : 100 ^ (digits + 1) ≤ 100 ^ 9 :=
      Nat.pow_le_pow_right (by decide) (by simp at short; omega)
    rw [pow_succ] at ceiling
    have maxBound : 100 ^ 9 ≤ U64.max := by rw [U64.max_eq]; decide
    have fits : value.val * 100 + 99 ≤ U64.max := by omega
    rw [proof_bcd_tail]
    simp only [runs, List.head?_cons, bind_ok, appendAll]
    apply spec_bind (append_exact value byte fits)
    intro result decoded
    cases result with
    | Err err =>
      simp only at decoded
      rw [← decoded]
      simp [spec_ok]
    | Ok total =>
      simp only at decoded
      rw [← decoded]
      have bound := appendPair_bound byte value.val total.val decoded.symm
      apply ih next tail total (digits + 1)
      · rw [pow_succ]
        omega
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using short

theorem iterator_exact {I : Type} (iterator : core.iter.traits.iterator.Iterator I U8)
    (remaining : I → List U8) (law : NextLaw iterator remaining) (state : I)
    (wire : List U8) (lsbOrder : Bool) (short : wire.length ≤ 9)
    (ordered : remaining state = if lsbOrder then wire else wire.reverse) :
    proof_bcd_magnitude iterator state ⦃ result =>
      (match result with
      | .Err err => .Err err
      | .Ok (total, negative) => .Ok (total.val, negative)) =
      magnitude (if lsbOrder then wire else wire.reverse) ⦄ := by
  rw [← ordered]
  have fits : (remaining state).length ≤ 9 := by rw [ordered]; cases lsbOrder <;> simpa
  obtain ⟨next, runs, tail⟩ := law state
  rw [proof_bcd_magnitude, runs]
  cases bytes : remaining state with
  | nil => simp [magnitude, spec_ok]
  | cons byte rest =>
    rw [bytes] at tail fits
    simp only [List.head?_cons, bind_ok, magnitude]
    apply spec_bind (first_exact byte)
    intro result decoded
    cases result with
    | Err err =>
      simp only at decoded
      rw [← decoded]
      simp [spec_ok]
    | Ok pair =>
      rcases pair with ⟨value, sign⟩
      simp only at decoded
      rw [← decoded]
      have bound : value.val < 100 ^ 1 := firstPair_bound _ _ _ decoded.symm
      apply spec_bind (tail_exact iterator remaining law rest next tail value sign 1 bound
        (by simpa [Nat.add_comm] using fits))
      rintro ⟨result, _⟩ correct
      cases result <;> cases expected : appendAll rest value.val <;> simp_all [spec_ok]

#print axioms iterator_exact
end ProductionBcd
