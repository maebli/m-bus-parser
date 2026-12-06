import ProductionWiredFieldExtent
import BcdVariableOrderOnWired
import VariableIntegerOrderOnWired
import VariableFieldSyntaxOnWired

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionWiredFieldExtent

namespace ProductionWiredVariableFieldExtent

def VariableIntegerExtent : Prop :=
  ∀ (input : Slice U8) (width : Usize) (order : Bool), width.val ≤ 64 →
    DataFieldCoding.proof_variable_integer input width order ⦃ FieldExtent input ⦄

private theorem packed_decimal_bound (input : Slice U8) (width : Nat) (sign : I32)
    (order : Bool) (result : core.result.Result Data DataRecordError)
    (checked : ProductionBcd.variableAgrees input.val width sign order result) :
    FieldExtent input result := by
  cases result with
  | Err _ => trivial
  | Ok field =>
    unfold ProductionBcd.variableAgrees at checked
    split at checked
    · obtain ⟨decoded, _, agreed⟩ := checked
      cases decoded with
      | Err _ => contradiction
      | Ok _ => simpa [FieldExtent, agreed.2] using (show width + 1 ≤ input.val.length by assumption)
    · contradiction

theorem extent_of_integer (integer : VariableIntegerExtent) : CodingExtent .VariableLength := by
  intro input order
  cases first : input.val.head? with
  | none =>
    rw [ProductionBcd.missing_variable_ordered input order (List.head?_eq_none_iff.mp first)]
    exact (spec_ok _).mpr trivial
  | some tag =>
    by_cases text : tag.val ≤ 191
    · apply spec_mono (ProductionFieldExtras.text_correct input order tag first text)
      intro result checked
      cases result with
      | Err _ => trivial
      | Ok field =>
        unfold ProductionFieldExtras.textOutcome at checked
        split at checked
        · obtain ⟨_, decoded, same, _, extent, _, _⟩ := checked
          cases same
          simpa [FieldExtent, extent] using (show tag.val + 1 ≤ input.val.length by assumption)
        · contradiction
    by_cases positive : 192 ≤ tag.val ∧ tag.val ≤ 201
    · apply spec_mono (ProductionBcd.variable_ordered input order tag first (Or.inl positive))
      intro result checked
      exact packed_decimal_bound input _ _ order result (by simpa [positive.2] using checked)
    by_cases negative : 208 ≤ tag.val ∧ tag.val ≤ 217
    · have after : ¬ tag.val ≤ 201 := by omega
      apply spec_mono (ProductionBcd.variable_ordered input order tag first (Or.inr negative))
      intro result checked
      exact packed_decimal_bound input _ _ order result (by simpa [after] using checked)
    by_cases binary : 224 ≤ tag.val ∧ tag.val ≤ 246
    · exact ProductionIntegerPublic.variable_ordered input order tag (fun _ => FieldExtent input)
        (fun width => integer input width order) first binary.1 binary.2
    have reserved : ProductionFieldExtras.reservedVariableLength tag := by
      unfold ProductionFieldExtras.reservedVariableLength
      omega
    obtain ⟨payload, wire⟩ : ∃ payload, input.val = tag :: payload := by
      cases bytes : input.val with
      | nil => simp [bytes] at first
      | cons head payload => simpa [bytes] using first
    apply spec_mono (ProductionFieldExtras.variable_length_reserved input order tag payload wire reserved)
    intro result checked
    rw [checked]
    trivial

#print axioms extent_of_integer

end ProductionWiredVariableFieldExtent
