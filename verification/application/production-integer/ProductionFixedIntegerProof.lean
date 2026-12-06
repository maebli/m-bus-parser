import NarrowOnPublicNumeric

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionNarrowInteger

namespace ProductionIntegerPublic

abbrev Outcome := core.result.Result Data DataRecordError

def agrees (bytes : List U8) (width offset : Nat) (order : Bool) (out : Outcome) : Prop :=
  if width + offset ≤ bytes.length then
    match out with
    | .Ok d => d.size.val = width + offset ∧
        d.value = some (integerValue ((bytes.drop offset).take width) order)
    | .Err _ => False
  else out = .Err .InsufficientData

theorem fixedBody (input : Slice U8) (width : Usize) (order : Bool) :
    DataFieldCoding.proof_fixed_integer input width order ⦃ agrees input.val width.val 0 order ⦄ := by
  unfold DataFieldCoding.proof_fixed_integer
  by_cases fits : width.val ≤ input.val.length
  · have enough : ¬ Slice.len input < width := Nat.not_lt.mpr fits
    simp only [enough, ↓reduceIte]
    apply spec_bind (integer_correct input width order fits)
    intro d checked
    simp [agrees, fits, checked.1, checked.2]
  · have short : Slice.len input < width := Nat.lt_of_not_ge fits
    simp [short, agrees, fits]

def fixedWidth : DataFieldCoding → Option Usize
  | .Integer8Bit => some 1#usize
  | .Integer16Bit => some 2#usize
  | .Integer24Bit => some 3#usize
  | .Integer32Bit => some 4#usize
  | .Integer48Bit => some 6#usize
  | .Integer64Bit => some 8#usize
  | _ => none

theorem fixed_ordered (coding : DataFieldCoding) (input : Slice U8) (width : Usize) (order : Bool)
    (fixed : fixedWidth coding = some width) :
    DataFieldCoding.parse_with_order coding input order ⦃ agrees input.val width.val 0 order ⦄ := by
  cases coding <;> simp only [fixedWidth, Option.some.injEq, reduceCtorEq] at fixed <;>
    subst width <;> exact fixedBody input _ order

#print axioms fixed_ordered

end ProductionIntegerPublic
