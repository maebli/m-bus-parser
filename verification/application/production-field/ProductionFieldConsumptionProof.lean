import ProductionFieldsProof
import TrustedSizeOnFields

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionFields

private theorem integerSize (bytes : List U8) (width offset : Nat) (order : Bool) (d : Data)
    (result : ProductionIntegerPublic.agrees bytes width offset order (.Ok d)) :
    d.size.val = width + offset ∧ width + offset ≤ bytes.length := by
  unfold ProductionIntegerPublic.agrees at result
  split at result
  · exact ⟨result.1, by assumption⟩
  · contradiction

private theorem bcdSize (bytes : List U8) (width : Nat) (order : Bool) (d : Data)
    (result : ProductionBcd.fastAgrees bytes order width 1 (.Ok d)) :
    d.size.val = width ∧ width ≤ bytes.length := by
  unfold ProductionBcd.fastAgrees at result
  split at result
  · obtain ⟨_, _, _, _, _, size, _⟩ := result
    exact ⟨size, by assumption⟩
  · contradiction

private theorem bcdVariableSize (bytes : List U8) (width : Nat) (sign : I32) (order : Bool) (d : Data)
    (result : ProductionBcd.variableAgrees bytes width sign order (.Ok d)) :
    d.size.val = width + 1 ∧ width + 1 ≤ bytes.length := by
  unfold ProductionBcd.variableAgrees at result
  split at result
  · obtain ⟨inner, _, h⟩ := result
    cases inner with
    | Err e => contradiction
    | Ok d' => exact ⟨h.2, by assumption⟩
  · contradiction

private theorem variableSize (bytes : List U8) (order : Bool) (d : Data)
    (result : ProductionVariableField.outcome bytes order (.Ok d)) :
    bytes.head?.bind (fun tag => RecordFieldWidth.variableSize tag.val) = some d.size.val ∧
      d.size.val ≤ bytes.length := by
  unfold ProductionVariableField.outcome at result
  cases first : bytes.head? with
  | none => simp [first] at result
  | some tag =>
    simp only [first, Option.bind_some] at result ⊢
    split at result
    · rename_i text
      unfold ProductionFieldExtras.textOutcome at result
      split at result
      · obtain ⟨_, data, same, _, size, _, _⟩ := result
        cases same
        simp [RecordFieldWidth.variableSize, show tag.val < 192 by omega, size]
        omega
      · contradiction
    · rename_i afterText
      split at result
      · rename_i positive
        obtain ⟨size, fits⟩ := bcdVariableSize _ _ _ _ _ result
        simp [RecordFieldWidth.variableSize, show ¬ tag.val < 192 by omega,
          show tag.val / 16 = 12 by omega, show tag.val % 16 < 10 by omega, size]
        omega
      · rename_i afterPositive
        split at result
        · rename_i negative
          obtain ⟨size, fits⟩ := bcdVariableSize _ _ _ _ _ result
          simp [RecordFieldWidth.variableSize, show ¬ tag.val < 192 by omega,
            show tag.val / 16 = 13 by omega, show tag.val % 16 < 10 by omega, size]
          omega
        · split at result
          · rename_i binary
            obtain ⟨size, fits⟩ := integerSize _ _ _ _ _ result
            refine ⟨?_, by omega⟩
            rw [size]
            unfold RecordFieldWidth.variableSize ProductionIntegerPublic.binaryWidth
            split_ifs <;> first | omega | (apply congrArg some; omega)
          · contradiction

private theorem fixedBinaryDeclared (coding : DataFieldCoding) (width : Usize) (bytes : List U8)
    (known : ProductionIntegerPublic.fixedWidth coding = some width) :
    ProductionFieldSize.declaredSize coding bytes = some width.val := by
  cases coding <;> simp only [ProductionIntegerPublic.fixedWidth, Option.some.injEq, reduceCtorEq] at known <;>
    subst width <;> simp [ProductionFieldSize.declaredSize]

private theorem fixedBcdDeclared (coding : DataFieldCoding) (digits : Usize) (bytes : List U8)
    (known : ProductionBcd.fixedDigits coding = some digits) :
    ProductionFieldSize.declaredSize coding bytes = some (digits.val / 2) := by
  cases coding <;> simp only [ProductionBcd.fixedDigits, Option.some.injEq, reduceCtorEq] at known <;>
    subst digits <;> simp [ProductionFieldSize.declaredSize]

theorem accepted_extent (coding : DataFieldCoding) (input : Slice U8) (order : Bool) (d : Data)
    (decoded : outcome coding input order (.Ok d)) :
    ProductionFieldSize.declaredSize coding input.val = some d.size.val ∧ d.size.val ≤ input.val.length := by
  cases width : ProductionIntegerPublic.fixedWidth coding with
  | some n =>
    simp only [outcome, width] at decoded
    obtain ⟨size, fits⟩ := integerSize _ _ _ _ _ decoded
    simpa [size, fixedBinaryDeclared coding n input.val width] using (show n.val ≤ input.val.length by omega)
  | none =>
    cases digits : ProductionBcd.fixedDigits coding with
    | some n =>
      simp only [outcome, width, digits] at decoded
      obtain ⟨size, fits⟩ := bcdSize _ _ _ _ decoded
      simp [fixedBcdDeclared coding n input.val digits, size, fits]
    | none =>
      cases coding <;> simp only [ProductionIntegerPublic.fixedWidth, ProductionBcd.fixedDigits,
         reduceCtorEq] at width digits
      case VariableLength => exact variableSize input.val order d decoded
      case NoData | SelectionForReadout =>
        cases decoded
        simp [ProductionFieldSize.declaredSize]
      case SpecialFunctions code =>
        cases code <;> simp only [outcome, ProductionIntegerPublic.fixedWidth, ProductionBcd.fixedDigits,
          ProductionFieldExtras.specialResult, core.result.Result.Ok.injEq, reduceCtorEq] at decoded
        all_goals subst d; simp [ProductionFieldSize.declaredSize, Slice.len]
      case Real32Bit =>
        change .Ok d = ProductionFieldExtras.realValue input.val order at decoded
        rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, tail⟩⟩⟩⟩ <;>
          simp [wire, ProductionFieldExtras.realValue] at decoded
        subst d
        simp [ProductionFieldSize.declaredSize]
      case DateTypeG =>
        change .Ok d = FieldDecode.typeGOutcome input.val at decoded
        rcases wire : input.val with _ | ⟨b1, _ | ⟨b0, tail⟩⟩ <;> simp [wire, FieldDecode.typeGOutcome] at decoded
        subst d
        simp [ProductionFieldSize.declaredSize]
      case DateTimeTypeF =>
        change .Ok d = FieldDecode.typeFOutcome input.val at decoded
        rcases wire : input.val with _ | ⟨b3, _ | ⟨b2, _ | ⟨b1, _ | ⟨b0, tail⟩⟩⟩⟩ <;> simp [wire, FieldDecode.typeFOutcome] at decoded
        subst d
        simp [ProductionFieldSize.declaredSize]
      case DateTimeTypeJ =>
        change .Ok d = FieldDecode.typeJOutcome input.val at decoded
        rcases wire : input.val with _ | ⟨b2, _ | ⟨b1, _ | ⟨b0, tail⟩⟩⟩ <;> simp [wire, FieldDecode.typeJOutcome] at decoded
        subst d
        simp [ProductionFieldSize.declaredSize]
      case DateTimeTypeI =>
        change .Ok d = FieldDecode.typeIOutcome input.val at decoded
        rcases wire : input.val with _ | ⟨b5, _ | ⟨b4, _ | ⟨b3, _ | ⟨b2, _ | ⟨b1, _ | ⟨b0, tail⟩⟩⟩⟩⟩⟩ <;> simp [wire, FieldDecode.typeIOutcome] at decoded
        subst d
        simp [ProductionFieldSize.declaredSize]

theorem parse_size_agreement (coding : DataFieldCoding) (input : Slice U8)
    (header : Option LongTplHeader) (d : Data) (decoded : coding.parse input header = ok (.Ok d)) :
    coding.data_size input = ok (some d.size) ∧ d.size.val ≤ input.val.length := by
  have parse := parse_correct coding input header
  rw [decoded, spec_ok] at parse
  obtain ⟨declared, fits⟩ := accepted_extent coding input _ d parse
  refine ⟨?_, fits⟩
  have size := TrustedProductionFieldSize.size_correct coding input
  rw [declared] at size
  cases run : coding.data_size input with
  | ret result =>
    rw [run, spec_ok] at size
    cases result with
    | none => contradiction
    | some width =>
      have same : width = d.size := UScalar.eq_of_val_eq (Option.some.inj size)
      rw [same]
  | vis effect continuation => simp [run] at size
  | div => simp [run] at size

#print axioms parse_size_agreement
#print axioms accepted_extent

end ProductionFields
