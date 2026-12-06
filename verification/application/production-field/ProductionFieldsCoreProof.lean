import ProductionVariableFieldCoreProof
import ProductionBcdFastProof
import ProductionCalendarProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionFields

def outcome (coding : DataFieldCoding) (input : Slice U8) (order : Bool)
    : core.result.Result Data DataRecordError → Prop :=
  match ProductionIntegerPublic.fixedWidth coding, ProductionBcd.fixedDigits coding with
  | some width, _ => ProductionIntegerPublic.agrees input.val width.val 0 order
  | none, some digits => ProductionBcd.fastAgrees input.val order (digits.val / 2) 1
  | none, none => match coding with
    | .Real32Bit => fun out => out = ProductionFieldExtras.realValue input.val order
    | .VariableLength => ProductionVariableField.outcome input.val order
    | .SpecialFunctions kind => fun out => out = ProductionFieldExtras.specialResult input kind
    | .DateTypeG => fun out => out = FieldDecode.typeGOutcome input.val
    | .DateTimeTypeF => fun out => out = FieldDecode.typeFOutcome input.val
    | .DateTimeTypeJ => fun out => out = FieldDecode.typeJOutcome input.val
    | .DateTimeTypeI => fun out => out = FieldDecode.typeIOutcome input.val

    | _ => fun out => out = .Ok ⟨none, 0#usize⟩

set_option maxHeartbeats 1200000 in
theorem ordered (coding : DataFieldCoding) (input : Slice U8) (order : Bool) :
    coding.parse_with_order input order ⦃ outcome coding input order ⦄ := by
  cases width : ProductionIntegerPublic.fixedWidth coding with
  | some n =>
    have predicted : outcome coding input order =
        ProductionIntegerPublic.agrees input.val n.val 0 order := by
      simp [outcome, width]
    rw [predicted]
    exact ProductionIntegerPublic.fixed_ordered coding input n order width
  | none =>
    cases digits : ProductionBcd.fixedDigits coding with
    | some n =>
      have predicted : outcome coding input order =
          ProductionBcd.fastAgrees input.val order (n.val / 2) 1 := by
        simp [outcome, width, digits]
      rw [predicted]
      exact ProductionBcd.fixed_ordered coding n input order digits
    | none =>
      cases coding <;> simp only [ProductionIntegerPublic.fixedWidth, ProductionBcd.fixedDigits,
        reduceCtorEq] at width digits
      case NoData => exact (spec_ok _).mpr rfl
      case SelectionForReadout => exact (spec_ok _).mpr rfl
      case VariableLength => exact ProductionVariableField.ordered input order
      case Real32Bit => rw [ProductionFieldExtras.real32, spec_ok]; rfl
      case SpecialFunctions k => rw [ProductionFieldExtras.special, spec_ok]; rfl
      case DateTypeG => rw [ProductionCalendar.dateG, spec_ok]; rfl
      case DateTimeTypeF => rw [ProductionCalendar.dateTimeF, spec_ok]; rfl
      case DateTimeTypeJ => rw [ProductionCalendar.timeJ, spec_ok]; rfl
      case DateTimeTypeI => rw [ProductionCalendar.dateTimeI, spec_ok]; rfl

#print axioms ordered

end ProductionFields
