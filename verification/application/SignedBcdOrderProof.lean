import UnsignedBcdReversalProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace SignedBcd

open BcdMagnitude (scan decode_scan)
open UnsignedBcd (scan_unsigned)

def packSign (digit : Fin 10) : U8 :=
  U8.ofNatCore (240 + digit.val) (by
    change _ < 256
    have bound := digit.isLt
    omega)

private theorem unpackSign (digit : Fin 10) (first : Bool) :
    BcdMagnitude.digitPair (packSign digit) first = if first then some (digit.val, true) else none := by
  have bound := digit.isLt
  rw [BcdMagnitude.digitPair]
  have high : (packSign digit).val / 16 = 15 := by simp [packSign]; omega
  have low : (packSign digit).val % 16 = digit.val := by simp [packSign]; omega
  cases first <;> simp [high, low, show ¬ 9 < digit.val by omega]

def magnitude (digit : Fin 10) (suffix : List (Fin 100)) : Nat :=
  suffix.foldl (fun total pair => total * 100 + pair.val) digit.val

private theorem scan_sign_last (digit : Fin 10) (pairs : List (Fin 100)) (value : Nat) (negative : Bool) :
    scan (pairs.map UnsignedBcd.pack ++ [packSign digit]) false value negative = none := by
  induction pairs generalizing value with
  | nil => simp [scan, unpackSign]
  | cons pair rest ih =>
    simp [scan, UnsignedBcd.unpack, ih]

theorem wire_decode (digit : Fin 10) (suffix : List (Fin 100)) :
    let bytes := packSign digit :: suffix.map UnsignedBcd.pack
    BcdMagnitude.decodeFrom bytes true bytes.length 0 0 false = some (magnitude digit suffix, true) := by
  dsimp only
  rw [decode_scan _ _ _ _ _ _ (by simp)]
  simp [scan, unpackSign, scan_unsigned, magnitude]

theorem reverse_decode (digit : Fin 10) (suffix : List (Fin 100)) :
    let bytes := packSign digit :: suffix.map UnsignedBcd.pack
    BcdMagnitude.decodeFrom bytes false bytes.length 0 0 false =
      if suffix = [] then some (digit.val, true) else none := by
  dsimp only
  rw [decode_scan _ _ _ _ _ _ (by simp)]
  cases reversed : suffix.reverse with
  | nil =>
    have empty : suffix = [] := List.reverse_eq_nil_iff.mp reversed
    subst suffix
    simp [scan, unpackSign]
  | cons pair rest =>
    have nonempty : suffix ≠ [] := by
      intro empty
      simp [empty] at reversed
    simp [← List.map_reverse, reversed, scan, UnsignedBcd.unpack, scan_sign_last, nonempty]

theorem rust_wire_order (bytes : Slice U8) (digit : Fin 10) (suffix : List (Fin 100))
    (wire : bytes.val = packSign digit :: suffix.map UnsignedBcd.pack) (short : suffix.length + 1 ≤ 9) :
    bcd_integer_magnitude bytes true ⦃ result =>
      ∃ value : U64, result = .Ok (value, true) ∧ value.val = magnitude digit suffix ⦄ := by
  apply spec_mono (BcdMagnitude.magnitude_correct bytes true (by simpa [wire] using short))
  intro result checked
  rw [wire, wire_decode] at checked
  cases result with
  | Err error => simp [BcdMagnitude.agrees] at checked
  | Ok pair =>
    obtain ⟨value, sign⟩ := pair
    obtain ⟨eq, rfl⟩ := Option.some.inj checked |> Prod.mk.inj
    exact ⟨value, rfl, eq.symm⟩

theorem rust_reverse_order (bytes : Slice U8) (digit : Fin 10) (suffix : List (Fin 100))
    (wire : bytes.val = packSign digit :: suffix.map UnsignedBcd.pack)
    (nonempty : suffix ≠ []) (short : suffix.length + 1 ≤ 9) :
    bcd_integer_magnitude bytes false ⦃ result =>
      result = .Err (.DataInformationError .InvalidValueInformation) ⦄ := by
  apply spec_mono (BcdMagnitude.magnitude_correct bytes false (by simpa [wire] using short))
  intro result checked
  rw [wire, reverse_decode, ite_eq_right nonempty] at checked
  cases result with
  | Err error => simpa [BcdMagnitude.agrees] using checked
  | Ok pair => cases pair; simp [BcdMagnitude.agrees] at checked

theorem rust_single_byte (bytes : Slice U8) (digit : Fin 10) (forward : Bool)
    (wire : bytes.val = [packSign digit]) :
    bcd_integer_magnitude bytes forward ⦃ result =>
      ∃ value : U64, result = .Ok (value, true) ∧ value.val = digit.val ⦄ := by
  cases forward with
  | true => exact rust_wire_order bytes digit [] wire (by decide)
  | false =>
    apply spec_mono (BcdMagnitude.magnitude_correct bytes false (by simp [wire]))
    intro result checked
    rw [wire, show [packSign digit] = packSign digit :: ([] : List (Fin 100)).map UnsignedBcd.pack from rfl,
      reverse_decode, ite_eq_left rfl] at checked
    cases result with
    | Err error => simp [BcdMagnitude.agrees] at checked
    | Ok pair =>
      obtain ⟨value, sign⟩ := pair
      obtain ⟨eq, rfl⟩ := Option.some.inj checked |> Prod.mk.inj
      exact ⟨value, rfl, eq.symm⟩

#print axioms rust_wire_order
#print axioms rust_reverse_order
#print axioms rust_single_byte

end SignedBcd
