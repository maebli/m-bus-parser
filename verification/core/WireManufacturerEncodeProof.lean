import RootWirelessManufacturerSemantics

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_core

namespace WireManufacturerEncode

def supported (value : Char) : Prop :=
  65 ≤ value.toNat ∧ value.toNat ≤ 90

def packed (a b c : Char) : Nat :=
  1024 * (a.toNat - 64) + 32 * (b.toNat - 64) + (c.toNat - 64)

theorem char_low_word (value : Char) :
    proof_char_to_u16 value ⦃ word => word.val = value.toNat % 65536 ⦄ := by
  simp [proof_char_to_u16, spec_ok]

theorem encode (manufacturer : ManufacturerCode) (a b c : Char)
    (bytes : manufacturer.code.val = [a, b, c])
    (first : supported a) (second : supported b) (third : supported c) :
    manufacturer.to_id ⦃ result => result.val = packed a b c ⦄ := by
  have a_bound : a.toNat < 65536 := by unfold supported at first; omega
  have b_bound : b.toNat < 65536 := by unfold supported at second; omega
  have c_bound : c.toNat < 65536 := by unfold supported at third; omega
  unfold ManufacturerCode.to_id
  simp [Array.index_usize, bytes, proof_char_to_u16, Nat.mod_eq_of_lt a_bound,
    Nat.mod_eq_of_lt b_bound, Nat.mod_eq_of_lt c_bound]
  unfold supported at first second third
  repeat' step
  simp_all [packed]
  omega

theorem encode_result (manufacturer : ManufacturerCode) (a b c : Char)
    (bytes : manufacturer.code.val = [a, b, c])
    (first : supported a) (second : supported b) (third : supported c) :
    ∃ result : U16, manufacturer.to_id = ok result ∧ result.val = packed a b c := by
  have checked := encode manufacturer a b c bytes first second third
  cases observed : manufacturer.to_id using Result.cases with
  | div => simp [observed] at checked
  | vis input next => simp [observed] at checked
  | ret result => exact ⟨result, rfl, by simpa [observed, spec_ok] using checked⟩

set_option maxRecDepth 4096 in
private theorem ascii_scalar (value : Nat) (bound : value < 256) : (Char.ofNat value).toNat = value :=
  (show ∀ i : Fin 256, (Char.ofNat i.val).toNat = i.val by decide) ⟨value, bound⟩

theorem decoded_roundtrip (word : U16) (manufacturer : ManufacturerCode)
    (decoded : ProductionManufacturerCode.agrees word (.Ok manufacturer)) :
    ∃ result : U16, manufacturer.to_id = ok result ∧ result.val = word.val % 32768 := by
  let a := word.val % 32768 / 1024
  let b := word.val % 32768 % 1024 / 32
  let c := word.val % 32768 % 32
  have digits : ProductionManufacturerCode.fields word = [a, b, c] := rfl
  obtain ⟨valid, letters⟩ := decoded
  rw [digits] at valid letters
  have bounds (value : Nat) (member : value ∈ [a, b, c]) :
      supported (Char.ofNat (64 + value)) ∧ (Char.ofNat (64 + value)).toNat = 64 + value := by
    obtain ⟨lower, upper⟩ := valid value member
    rw [supported, ascii_scalar _ (by omega)]
    omega
  obtain ⟨first, av⟩ := bounds a (by simp)
  obtain ⟨second, bv⟩ := bounds b (by simp)
  obtain ⟨third, cv⟩ := bounds c (by simp)
  obtain ⟨encoded, result, numeric⟩ := encode_result manufacturer _ _ _ letters first second third
  refine ⟨encoded, result, ?_⟩
  rw [numeric]
  simp only [packed, av, bv, cv, Nat.add_sub_cancel_left, a, b, c]
  omega

#print axioms char_low_word
#print axioms encode_result
#print axioms decoded_roundtrip

end WireManufacturerEncode
