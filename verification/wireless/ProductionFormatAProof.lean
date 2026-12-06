import ProductionFormatA

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace ProductionFormatA

def wireSize (length : Nat) : Nat :=
  length + 2 + 2 * ((length - 10 + 15) / 16)

def geometry (bytes : List U8) (declared : U8) : Prop :=
  11 ≤ declared.val + 1 ∧ bytes.length = wireSize (declared.val + 1)

def accepted (bytes : List U8) (validation : Option Unit) : Prop :=
  ∃ declared, bytes.head? = some declared ∧ geometry bytes declared ∧ validation = some ()

def agrees (data : Slice U8) (validation : Option Unit) : Option FormatAFrame → Prop
  | none => ¬ accepted data.val validation
  | some frame => accepted data.val validation ∧ frame.data = data ∧
      frame.length.val = data.val[0]!.val + 1

theorem strict_correct (data : Slice U8) (validation : Option Unit)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (residual :
      wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        FormatAFrame none = ok none)
    (validate : (∃ declared, data.val.head? = some declared ∧ geometry data.val declared) →
      validate_format_a_header data = ok validation) :
    FormatAFrame.new_strict data ⦃ agrees data validation ⦄ := by
  unfold FormatAFrame.new_strict
  rw [first]
  cases head : data.val.head? with
  | none =>
    simp [wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      residual, agrees, accepted, head, spec_ok]
  | some byte =>
    simp [wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift]
    step
    have lengthByte : length.val = byte.val + 1 := by
      simpa [core.convert.num.FromUsizeU8.from_val_eq] using length_post
    by_cases small : length.val < 11
    · simp [small, agrees, accepted, geometry, head, spec_ok]
      omega
    · simp [small]
      step
      step
      step
      have byteBound : byte.val < 256 := by scalar_tac
      have ceilBound : i2.val ≤ 16 := by
        rw [i2_post, Nat.ceilDiv_eq_add_pred_div]
        omega
      step; try scalar_tac
      step; try scalar_tac
      have wire : wire_length.val = wireSize (byte.val + 1) := by
        simp only [wireSize, Nat.ceilDiv_eq_add_pred_div] at *
        omega
      by_cases exact : data.val.length = wireSize (byte.val + 1)
      · have eligible : geometry data.val byte := ⟨by omega, exact⟩
        have validationEq := validate ⟨byte, head, eligible⟩
        have firstByte : data.val[0]? = some byte := by
          simpa only [List.head?_eq_getElem?] using head
        cases validation <;>
          simp [wire, exact, validationEq, residual, spec_ok, agrees, accepted, head,
            eligible, lengthByte, firstByte]
      · simp [wire, exact, agrees, accepted, head, geometry, spec_ok]

theorem strict_agrees_unique (data : Slice U8) (validation : Option Unit)
    (left right : Option FormatAFrame)
    (leftAgrees : agrees data validation left) (rightAgrees : agrees data validation right) :
    left = right := by
  cases left <;> cases right <;> simp only [agrees] at leftAgrees rightAgrees
  case none.none => rfl
  case none.some => exact (leftAgrees rightAgrees.1).elim
  case some.none => exact (rightAgrees leftAgrees.1).elim
  case some.some left right =>
    have sameData := leftAgrees.2.1.trans rightAgrees.2.1.symm
    have sameLength := UScalar.eq_of_val_eq (leftAgrees.2.2.trans rightAgrees.2.2.symm)
    cases left
    cases right
    simp_all

theorem strict_exact (data : Slice U8) (validation : Option Unit) (output : Option FormatAFrame)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (residual :
      wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        FormatAFrame none = ok none)
    (validate : (∃ declared, data.val.head? = some declared ∧ geometry data.val declared) →
      validate_format_a_header data = ok validation) :
    FormatAFrame.new_strict data = ok output ↔ agrees data validation output := by
  have correct := strict_correct data validation first residual validate
  constructor
  · intro returned
    simpa [returned, spec_ok] using correct
  · intro expected
    cases returned : FormatAFrame.new_strict data with
    | ret actual =>
      rw [returned, spec_ok] at correct
      exact congrArg ok (strict_agrees_unique data validation actual output correct expected)
    | vis effect continuation => simp [returned] at correct
    | div => simp [returned] at correct

theorem strict_frame_contains_ci (data : Slice U8) (validation : Option Unit) (frame : FormatAFrame)
    (matched : agrees data validation (some frame)) :
    ∃ ci, frame.data.val[12]? = some ci := by
  obtain ⟨⟨declared, _, shape, _⟩, sameData, _⟩ := matched
  obtain ⟨minimum, exactSize⟩ := shape
  have space : 12 < data.val.length := by
    unfold wireSize at exactSize
    omega
  rw [sameData]
  exact ⟨data.val[12], List.getElem?_eq_getElem space⟩

#print axioms strict_correct
#print axioms strict_exact
#print axioms strict_frame_contains_ci

end ProductionFormatA
