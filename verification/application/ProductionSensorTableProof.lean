import SensorTable

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.value_information

set_option linter.unusedSimpArgs false

namespace ProductionSensorTable

def legacyRow (code : Nat) : ValueLabel × List (UnitName × Int) × Int :=
  match code with
  | 0 => (.CurrentlySelectedApplication, [], 0)
  | 2 => (.RemainingBatteryLifeTime, [(.Month, 1)], 0)
  | 3 => (.RemainingBatteryLifeTime, [(.Year, 1)], 0)
  | 62 => (.MoistureLevel, [(.Percent, 1)], 0)
  | _ => (.Reserved, [], 0)

def Agrees (expected : ValueLabel × List (UnitName × Int) × Int) (row : VifInfo) : Prop :=
  row.labels.val = [expected.1] ∧
    row.units.val.map (fun unit => (unit.name, unit.exponent.val)) = expected.2.1 ∧
    row.scale.val = expected.2.2 ∧ row.offset.val = 0

theorem battery_life_days (first : U8) (bits : first.val % 128 = 116) (second : Option U8) :
    proof_main_head (some first) second ⦃ result =>
      match result with
      | .Ok row => Agrees (.RemainingBatteryLifeTime, [(.Day, 1)], 0) row
      | .Err _ => False ⦄ := by
  have masked : first &&& 127#u8 = 116#u8 := by
    apply UScalar.eq_of_val_eq
    change first.val &&& (2 ^ 7 - 1) = 116
    rw [Nat.and_two_pow_sub_one_eq_mod, bits]
  change first &&& 127#u8 = (⟨116#8⟩ : U8) at masked
  simp +decide [proof_main_head, proof_main_head_3, lift, bind_ok, masked, UScalar.lt_equiv,
    Agrees, Array.make, Array.val_to_slice, Std.Array.empty, VifInfo.EMPTY, spec_ok]

def SplitFirstLaw : Prop :=
  ∀ bytes : Slice U8, core.slice.Slice.split_first bytes = ok
    (bytes.val.head?.map fun byte => (byte, bytes.drop 1#usize))

def OptionTryLaw : Prop :=
  (∀ item : Option (U8 × Slice U8), core.option.Option.Insts.CoreOpsTry_traitTry.branch item =
    ok (match item with | some value => .Continue value | none => .Break none)) ∧
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    ValueInformationFieldExtension none = ok none

def remaining (coding : ValueInformationCoding) (bytes : List U8) : List U8 :=
  match coding with
  | .MainVIFExtension => if bytes.head? = some 0xFD#u8 then bytes.drop 2 else bytes.drop 1
  | .AlternateVIFExtension => bytes.drop 1
  | .ManufacturerSpecific => []
  | _ => bytes

private theorem next_extension (split : SplitFirstLaw) (branch : OptionTryLaw) (bytes : Slice U8) :
    ValueInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorValueInformationFieldExtension.next bytes =
      ok (bytes.val.head?.map (fun byte => ⟨byte⟩), bytes.drop 1#usize) := by
  unfold ValueInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorValueInformationFieldExtension.next
  simp only [split bytes, bind_ok, branch.1]
  cases wire : bytes.val with
  | nil =>
    have unchanged : bytes.drop 1#usize = bytes := by
      apply Slice.ext
      simp [wire]
    simp [branch.2, unchanged]
  | cons byte tail => simp

theorem orthogonal_selector (split : SplitFirstLaw) (branch : OptionTryLaw)
    (coding : ValueInformationCoding) (ext : Option ValueInformationFieldExtensions) :
    orthogonal_chain coding ext ⦃ result =>
      result.val = remaining coding (ext.getD (Array.to_slice (Std.Array.empty U8))).val ⦄ := by
  let bytes := ext.getD (Array.to_slice (Std.Array.empty U8))
  have init : core.option.Option.unwrap_or ext (Array.to_slice (Std.Array.empty U8)) = bytes := by
    cases ext <;> rfl
  change orthogonal_chain coding ext ⦃ result => result.val = remaining coding bytes.val ⦄
  cases coding <;>
    simp only [orthogonal_chain, lift, bind_ok, init, next_extension split branch, spec_ok, remaining]
  · cases wire : bytes.val with
    | nil => simp [wire, core.option.Option.is_some_and]
    | cons byte tail =>
      simp [wire, core.option.Option.is_some_and,
        orthogonal_chain.closure.Insts.CoreOpsFunctionFnOnceTupleValueInformationFieldExtensionBool,
        orthogonal_chain.closure.Insts.CoreOpsFunctionFnOnceTupleValueInformationFieldExtensionBool.call_once]
      split <;> simp_all [spec_ok]
  · simp [spec_ok]
  · rfl

def selectorCode (selector : Option U8) : Nat :=
  (selector.map (fun byte => byte.val % 128)).getD 127

theorem main_nested (first : U8) (bits : first.val % 128 = 125) (second : Option U8)
    (expected : ValueLabel × List (UnitName × Int) × Int)
    (lookup : nested_main_vife_info second ⦃ Agrees expected ⦄) :
    proof_main_head (some first) second ⦃ result =>
      match result with
      | .Ok row => Agrees expected row
      | .Err _ => False ⦄ := by
  have masked : first &&& 127#u8 = 125#u8 := by
    apply UScalar.eq_of_val_eq
    change first.val &&& (2 ^ 7 - 1) = 125
    rw [Nat.and_two_pow_sub_one_eq_mod, bits]
  change first &&& 127#u8 = (⟨125#8⟩ : U8) at masked
  simp +decide [proof_main_head, proof_main_head_3, lift, bind_ok, masked, UScalar.lt_equiv]
  apply spec_bind lookup
  intro row agrees
  simpa only [spec_ok] using agrees

theorem nested_wire (split : SplitFirstLaw) (branch : OptionTryLaw)
    (extensions : Slice U8) (selector : U8) (modifiers : List U8)
    (wire : extensions.val = 0xFD#u8 :: selector :: modifiers)
    (expected : ValueLabel × List (UnitName × Int) × Int)
    (lookup : nested_main_vife_info (some selector) ⦃ Agrees expected ⦄) :
    (proof_main_head (some 0xFD#u8) (some selector) ⦃ result =>
      match result with
      | .Ok row => Agrees expected row
      | .Err _ => False ⦄) ∧
    (orthogonal_chain .MainVIFExtension (some extensions) ⦃ chain => chain.val = modifiers ⦄) := by
  refine ⟨main_nested _ (by decide) _ _ lookup, ?_⟩
  simpa [remaining, wire] using orthogonal_selector split branch .MainVIFExtension (some extensions)

#print axioms battery_life_days
#print axioms orthogonal_selector
#print axioms nested_wire

end ProductionSensorTable
