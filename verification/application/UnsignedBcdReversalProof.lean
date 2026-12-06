import RecordBcdDecode

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information

namespace UnsignedBcd

open BcdMagnitude (scan decode_scan)

def pack (pair : Fin 100) : U8 :=
  U8.ofNatCore (16 * (pair.val / 10) + pair.val % 10) (by
    change _ < 256
    have bound := pair.isLt
    omega)

theorem unpack (pair : Fin 100) (first : Bool) :
    BcdMagnitude.digitPair (pack pair) first = some (pair.val, false) := by
  have bound := pair.isLt
  simp only [BcdMagnitude.digitPair, pack, U8.ofNatCore_val_eq]
  have high : (16 * (pair.val / 10) + pair.val % 10) / 16 = pair.val / 10 := by omega
  have low : (16 * (pair.val / 10) + pair.val % 10) % 16 = pair.val % 10 := by omega
  simp [high, low, show pair.val / 10 ≠ 15 by omega, show ¬ 9 < pair.val / 10 by omega,
    show ¬ 9 < pair.val % 10 by omega, Nat.div_add_mod']

def littleValue : List (Fin 100) → Nat
  | [] => 0
  | pair :: rest => pair.val + 100 * littleValue rest

theorem littleValue_injective (left right : List (Fin 100)) (width : left.length = right.length)
    (equal : littleValue left = littleValue right) : left = right := by
  induction left generalizing right with
  | nil => simpa using width
  | cons pair rest ih =>
    cases right with
    | nil => simp at width
    | cons other tail =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at width
      simp only [littleValue] at equal
      have pairLt := pair.isLt
      have otherLt := other.isLt
      have samePair : pair = other := Fin.ext (by omega)
      have sameRest : littleValue rest = littleValue tail := by omega
      exact congrArg₂ List.cons samePair (ih tail width sameRest)

def wirePairs (pairs : List (Fin 100)) (forward : Bool) : List (Fin 100) :=
  if forward then pairs else pairs.reverse

def magnitude (pairs : List (Fin 100)) (forward : Bool) : Nat :=
  littleValue (wirePairs pairs forward).reverse

theorem orders_agree (pairs : List (Fin 100)) :
    magnitude pairs true = magnitude pairs false ↔ pairs.reverse = pairs := by
  simp only [magnitude, wirePairs, ite_true, Bool.false_eq_true, ite_false, List.reverse_reverse]
  exact ⟨littleValue_injective _ _ (by simp), congrArg littleValue⟩

private theorem fold_reverse (pairs : List (Fin 100)) (initial : Nat) :
    pairs.reverse.foldl (fun value (pair : Fin 100) => value * 100 + pair.val) initial =
      littleValue pairs + 100 ^ pairs.length * initial := by
  induction pairs with
  | nil => simp [littleValue]
  | cons pair rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      littleValue, List.length_cons, Nat.pow_succ]
    ring

theorem scan_unsigned (suffix : List (Fin 100)) (first : Bool) (value : Nat) (negative : Bool) :
    scan (suffix.map pack) first value negative =
      some (suffix.foldl (fun total pair => total * 100 + pair.val) value, negative) := by
  induction suffix generalizing first value with
  | nil => rfl
  | cons pair rest ih =>
    simp [scan, unpack, ih]

theorem decode_pairs (pairs : List (Fin 100)) (forward : Bool) :
    BcdMagnitude.decodeFrom (pairs.map pack) forward pairs.length 0 0 false =
      some (magnitude pairs forward, false) := by
  rw [decode_scan _ forward pairs.length 0 0 false (by simp)]
  have ordered : (if forward then pairs.map pack else (pairs.map pack).reverse) =
      (wirePairs pairs forward).map pack := by cases forward <;> simp [wirePairs]
  rw [ordered, List.drop_zero, scan_unsigned]
  have folded := fold_reverse (wirePairs pairs forward).reverse 0
  simpa [magnitude] using congrArg (fun value => some (value, false)) folded

theorem rust_magnitude (bytes : Slice U8) (pairs : List (Fin 100)) (forward : Bool)
    (wire : bytes.val = pairs.map pack) (short : pairs.length ≤ 9) :
    bcd_integer_magnitude bytes forward ⦃ result =>
      ∃ value : U64, result = .Ok (value, false) ∧ value.val = magnitude pairs forward ⦄ := by
  apply spec_mono (BcdMagnitude.magnitude_correct bytes forward (by simpa [wire] using short))
  intro result checked
  rw [wire, List.length_map, decode_pairs] at checked
  cases result with
  | Err error => simp [BcdMagnitude.agrees] at checked
  | Ok pair =>
    obtain ⟨value, sign⟩ := pair
    obtain ⟨eq, rfl⟩ := (Option.some.inj checked |> Prod.mk.inj)
    exact ⟨value, rfl, eq.symm⟩

theorem rust_orders_agree (bytes : Slice U8) (pairs : List (Fin 100))
    (wire : bytes.val = pairs.map pack) (short : pairs.length ≤ 9) :
    bcd_integer_magnitude bytes true ⦃ first =>
      ∃ left : U64, first = .Ok (left, false) ∧
        bcd_integer_magnitude bytes false ⦃ second =>
          ∃ right : U64, second = .Ok (right, false) ∧ (left = right ↔ pairs.reverse = pairs) ⦄ ⦄ := by
  apply spec_mono (rust_magnitude bytes pairs true wire short)
  rintro _ ⟨left, rfl, leftValue⟩
  refine ⟨left, rfl, spec_mono (rust_magnitude bytes pairs false wire short) ?_⟩
  rintro _ ⟨right, rfl, rightValue⟩
  refine ⟨right, rfl, ?_⟩
  rw [UScalar.eq_equiv, leftValue, rightValue, orders_agree]

theorem reversal_agrees (pairs : List (Fin 100)) (forward : Bool) :
    magnitude pairs forward = magnitude pairs.reverse forward ↔ pairs.reverse = pairs := by
  cases forward with
  | false =>
    simpa [magnitude, wirePairs, eq_comm] using orders_agree pairs
  | true =>
    simpa [magnitude, wirePairs] using orders_agree pairs

theorem rust_reversal_agrees (bytes reversedBytes : Slice U8) (pairs : List (Fin 100))
    (forward : Bool) (wire : bytes.val = pairs.map pack)
    (reversed : reversedBytes.val = bytes.val.reverse) (short : pairs.length ≤ 9) :
    bcd_integer_magnitude bytes forward ⦃ first =>
      ∃ left : U64, first = .Ok (left, false) ∧
        bcd_integer_magnitude reversedBytes forward ⦃ second =>
          ∃ right : U64, second = .Ok (right, false) ∧ (left = right ↔ pairs.reverse = pairs) ⦄ ⦄ := by
  have reverseWire : reversedBytes.val = pairs.reverse.map pack := by
    simp [reversed, wire]
  have reverseShort : pairs.reverse.length ≤ 9 := by simpa using short
  apply spec_mono (rust_magnitude bytes pairs forward wire short)
  rintro _ ⟨left, rfl, leftValue⟩
  refine ⟨left, rfl, spec_mono (rust_magnitude reversedBytes pairs.reverse forward reverseWire reverseShort) ?_⟩
  rintro _ ⟨right, rfl, rightValue⟩
  refine ⟨right, rfl, ?_⟩
  rw [UScalar.eq_equiv, leftValue, rightValue, reversal_agrees]

#print axioms orders_agree
#print axioms rust_orders_agree
#print axioms rust_reversal_agrees

end UnsignedBcd
