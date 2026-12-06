import ManufacturerDirect.Funs

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ProductionManufacturerCode

def fields (word : U16) : List Nat :=
  let bits := word.val % 32768
  [bits / 1024, bits % 1024 / 32, bits % 32]

def agrees (word : U16) (out : core.result.Result ManufacturerCode ApplicationLayerError) : Prop :=
  let digits := fields word
  let valid := ∀ digit ∈ digits, 1 ≤ digit ∧ digit ≤ 26
  match out with
  | .Ok code => valid ∧ code.code.val = digits.map (fun digit => Char.ofNat (64 + digit))
  | .Err (.InvalidManufacturerCode actual) => actual = word ∧ ¬ valid
  | .Err _ => False

set_option maxRecDepth 4096 in
private theorem byte_char (n : Nat) (bound : n < 256) : (Char.ofNat n).toNat = n :=
  (show ∀ i : Fin 256, (Char.ofNat i.val).toNat = i.val by decide) ⟨n, bound⟩

theorem exact_code (word : U16) : ManufacturerCode.from_id word ⦃ out => agrees word out ⦄ := by
  have masked : (word &&& ManufacturerCode.CODE_MASK).val = word.val % 32768 := by
    simpa [ManufacturerCode.CODE_MASK] using Nat.and_two_pow_sub_one_eq_mod word.val 15
  unfold ManufacturerCode.from_id
  simp [lift, proof_char_from_byte, m_bus_application_layer.core.char.methods.Char.is_ascii_uppercase]
  step
  step
  step
  step
  step
  step
  step
  step
  simp [i_post, masked] at i1_post i4_post i8_post
  have representation : fields word = [i1.val, i5.val, i8.val] := by
    simp [fields, i1_post, i5_post, i4_post, i8_post]
  have first : i2.val < 256 := by omega
  have second : i6.val < 256 := by omega
  have third : i9.val < 256 := by omega
  simp only [Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second, Nat.mod_eq_of_lt third,
    byte_char _ first, byte_char _ second, byte_char _ third]
  by_cases a : 65 ≤ i2.val ∧ i2.val ≤ 90 <;> by_cases b : 65 ≤ i6.val ∧ i6.val ≤ 90 <;>
    by_cases c : 65 ≤ i9.val ∧ i9.val ≤ 90 <;>
      simp only [a, b, c, ↓reduceIte, spec_ok] <;>
      simp [agrees, representation, Nat.add_comm 64, i2_post, i6_post, i9_post] <;> omega

def predict (word : U16) : core.result.Result ManufacturerCode ApplicationLayerError :=
  if ∀ digit ∈ fields word, 1 ≤ digit ∧ digit ≤ 26 then
    .Ok ⟨Array.make 3#usize ((fields word).map (fun digit => Char.ofNat (64 + digit)))
      (by simp [fields])⟩
  else .Err (.InvalidManufacturerCode word)

theorem exact_result (word : U16) : ManufacturerCode.from_id word = ok (predict word) := by
  have verified := exact_code word
  cases output : ManufacturerCode.from_id word with
  | div => simp [output] at verified
  | vis _ _ => simp [output] at verified
  | ret result =>
    have observed : agrees word result := by simpa [output, spec_ok] using verified
    cases result with
    | Ok code =>
      rcases observed with ⟨valid, letters⟩
      unfold predict
      split
      · apply congrArg ok
        apply congrArg core.result.Result.Ok
        cases code with
        | mk chars =>
          congr 1
          exact (Array.eq_iff _ _).2 (by simpa using letters)
      · rename_i invalid
        exact (invalid valid).elim
    | Err error =>
      cases error <;> simp [agrees] at observed
      case InvalidManufacturerCode actual =>
        rcases observed with ⟨rfl, invalid⟩
        simp [predict, invalid]

#print axioms exact_code
#print axioms exact_result

end ProductionManufacturerCode
