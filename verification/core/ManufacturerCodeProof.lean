import FormatA

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace PackedManufacturer

def fields (word : Nat) : List Nat :=
  let bits := word % 32768
  [bits / 1024, bits % 1024 / 32, bits % 32]

def letterField (value : Nat) : Prop := 0 < value ∧ value < 27

def hasCode (word : U16) : core.result.Result ManufacturerCode ApplicationLayerError → Prop
  | .Ok result =>
    (∀ value ∈ fields word.val, letterField value) ∧
      result.code.val = (fields word.val).map (fun value => Char.ofNat (value + 64))
  | .Err (.InvalidManufacturerCode reported) =>
    reported = word ∧ ¬(∀ value ∈ fields word.val, letterField value)
  | .Err _ => False

private theorem table_entry (index : Nat) (fits : index < 27) :
    ManufacturerCode.from_id.LETTERS.val[index]'(by simpa using fits) = Char.ofNat (index + 64) := by
  have entries : ∀ i : Fin 27,
      ManufacturerCode.from_id.LETTERS.val[i.val]'(by simp) =
        Char.ofNat (i.val + 64) := by
    simp only [ManufacturerCode.from_id.LETTERS]
    decide
  exact entries ⟨index, fits⟩

theorem from_id_correct (word : U16) :
    ManufacturerCode.from_id word ⦃ hasCode word ⦄ := by
  unfold ManufacturerCode.from_id
  simp [lift]
  step
  step
  step
  step
  step
  have masked : (word &&& ManufacturerCode.CODE_MASK).val = word.val % 32768 := by
    simpa [ManufacturerCode.CODE_MASK] using Nat.and_two_pow_sub_one_eq_mod word.val 15
  have representation : fields word.val = [i1.val, i3.val, i4.val] := by
    simp [fields, i1_post, i3_post, i4_post, i2_post, i_post, masked]
  simp only [UScalar.eq_equiv]
  by_cases firstLow : i1.val = 0
  · simp [firstLow, spec_ok, hasCode, representation, letterField]
  by_cases firstHigh : 27 ≤ i1.val
  · simp [firstLow, firstHigh, spec_ok, hasCode, representation, letterField, Nat.not_lt_of_ge firstHigh]
  by_cases secondLow : i3.val = 0
  · simp [firstLow, firstHigh, secondLow, spec_ok, hasCode, representation, letterField]
  by_cases secondHigh : 27 ≤ i3.val
  · simp [firstLow, firstHigh, secondLow, secondHigh, spec_ok, hasCode, representation, letterField,
      Nat.not_lt_of_ge secondHigh]
  by_cases thirdLow : i4.val = 0
  · simp [firstLow, firstHigh, secondLow, secondHigh, thirdLow, spec_ok, hasCode, representation, letterField]
  by_cases thirdHigh : 27 ≤ i4.val
  · simp [firstLow, firstHigh, secondLow, secondHigh, thirdLow, thirdHigh, spec_ok, hasCode,
      representation, letterField, Nat.not_lt_of_ge thirdHigh]
  simp [firstLow, firstHigh, secondLow, secondHigh, thirdLow, thirdHigh]
  step
  step
  step
  have firstBound : i1.val < 27 := by omega
  have secondBound : i3.val < 27 := by omega
  have thirdBound : i4.val < 27 := by omega
  simp [hasCode, representation, letterField, c_post, c1_post, c2_post, table_entry, firstBound,
    secondBound, thirdBound, Nat.pos_of_ne_zero firstLow, Nat.pos_of_ne_zero secondLow,
    Nat.pos_of_ne_zero thirdLow]

#print axioms from_id_correct

end PackedManufacturer
