import ProductionVariableIntegerOrderProof
import ProductionVariableIntegerBodyProof
import ProductionBcdVariableOrderProof
import ProductionFieldExtrasProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionVariableField

def outcome (bytes : List U8) (order : Bool) (out : core.result.Result Data DataRecordError) : Prop :=
  match bytes.head? with
  | none => out = .Err .InsufficientData
  | some tag =>
    if tag.val ≤ 191 then ProductionFieldExtras.textOutcome bytes tag order out
    else if 192 ≤ tag.val ∧ tag.val ≤ 201 then
      ProductionBcd.variableAgrees bytes (tag.val - 192) 1#i32 order out
    else if 208 ≤ tag.val ∧ tag.val ≤ 217 then
      ProductionBcd.variableAgrees bytes (tag.val - 208) (-1)#i32 order out
    else if 224 ≤ tag.val ∧ tag.val ≤ 246 then
      ProductionIntegerPublic.agrees bytes (ProductionIntegerPublic.binaryWidth tag) 1 order out
    else out = .Err (.DataInformationError (.Unimplemented (toStr "Variable length parsing for reserved length values")))

theorem ordered (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .VariableLength input order ⦃ outcome input.val order ⦄ := by
  cases head : input.val.head? with
  | none =>
    have empty : input.val = [] := List.head?_eq_none_iff.mp head
    rw [ProductionBcd.missing_variable_ordered input order empty, spec_ok]
    simp [outcome, head]
  | some tag =>
    by_cases text : tag.val ≤ 191
    · apply spec_mono (ProductionFieldExtras.text_correct input _ tag head text)
      intro out checked
      simpa only [outcome, head, text, ↓reduceIte] using checked
    by_cases pos : 192 ≤ tag.val ∧ tag.val ≤ 201
    · apply spec_mono (ProductionBcd.variable_ordered input order tag head (Or.inl pos))
      intro out checked
      simpa only [outcome, head, text, pos, pos.2, and_self, ↓reduceIte] using checked
    by_cases neg : 208 ≤ tag.val ∧ tag.val ≤ 217
    · have after : ¬ tag.val ≤ 201 := by omega
      apply spec_mono (ProductionBcd.variable_ordered input order tag head (Or.inr neg))
      intro out checked
      simpa only [outcome, head, text, pos, neg, after, and_false, and_self, ↓reduceIte] using checked
    by_cases binary : 224 ≤ tag.val ∧ tag.val ≤ 246
    · apply spec_mono (ProductionIntegerPublic.variable_ordered input order tag
        (fun width => ProductionIntegerPublic.agrees input.val width 1 order)
        (fun width => ProductionIntegerPublic.variable_body input width order) head binary.1 binary.2)
      intro out checked
      simpa only [outcome, head, text, pos, neg, binary, and_self, ↓reduceIte] using checked
    have reserved : ProductionFieldExtras.reservedVariableLength tag := by
      unfold ProductionFieldExtras.reservedVariableLength
      omega
    have wire : input.val = tag :: input.val.tail := by
      cases h : input.val with
      | nil => simp [h] at head
      | cons first rest =>
        simp [h] at head
        simp [head]
    apply spec_mono (ProductionFieldExtras.variable_length_reserved input _ tag input.val.tail wire reserved)
    intro out checked
    simpa only [outcome, head, text, pos, neg, binary, ↓reduceIte] using checked

#print axioms ordered

end ProductionVariableField
