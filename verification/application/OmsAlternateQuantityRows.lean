import VifMetadataOnFormat
import ProductionRecordHeaderTotalProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionVifMetadataPath

namespace OmsAlternateQuantityRows

inductive Quantity
  | wattHours | reactiveWattHours | joules | calories | reactivePower
  | humidity | frequency | temperatureLimit | cumulativePower

def Quantity.width : Quantity → Nat
  | .wattHours | .reactiveWattHours | .joules | .humidity => 2
  | .calories | .reactivePower | .frequency | .temperatureLimit => 4
  | .cumulativePower => 8

def Quantity.firstCode : Quantity → Nat
  | .wattHours => 0
  | .reactiveWattHours => 2
  | .joules => 8
  | .calories => 12
  | .reactivePower => 20
  | .humidity => 26
  | .frequency => 44
  | .temperatureLimit => 116
  | .cumulativePower => 120

def Quantity.labels : Quantity → List ValueLabel
  | .wattHours | .joules | .calories => [.Energy]
  | .reactiveWattHours => [.ReactiveEnergy]
  | .reactivePower => [.ReactivePower]
  | .humidity => [.RelativeHumidity]
  | .frequency => [.Frequency]
  | .temperatureLimit => [.ColdWarmTemperatureLimit]
  | .cumulativePower => [.CumulativeMaximumOfActivePower]

def Quantity.units : Quantity → List (UnitName × Int)
  | .wattHours => [(.Watt, 1), (.Hour, 1)]
  | .reactiveWattHours => [(.ReactiveWatt, 1), (.Hour, 1)]
  | .joules => [(.Joul, 1)]
  | .calories => [(.Calorie, 1)]
  | .reactivePower => [(.ReactiveWatt, 1)]
  | .humidity => [(.Percent, 1)]
  | .frequency => [(.Hertz, 1)]
  | .temperatureLimit => [(.Celsius, 1)]
  | .cumulativePower => [(.Watt, 1)]

def Quantity.baseExponent : Quantity → Int
  | .wattHours | .calories => 5
  | .reactiveWattHours => 3
  | .joules => 8
  | .reactivePower => 0
  | .humidity => -1
  | .frequency | .temperatureLimit | .cumulativePower => -3

def metadata (row : VifInfo) :=
  (row.labels.val, row.units.val.map (fun u => (u.name, u.exponent.val)), row.scale.val, row.offset.val)

def gives (expected : List ValueLabel × List (UnitName × Int) × Int × Int) :
    core.result.Result VifInfo m_bus_application_layer.data_information.DataInformationError → Prop
  | .Ok row => metadata row = expected
  | .Err _ => False

private theorem mask_literal (bits : BitVec 8) :
    (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem annex_b_alternate_head (quantity : Quantity) (index : Fin quantity.width)
    (continues : Bool) (next : Option U8) :
    let code := quantity.firstCode + index.val + (if continues then 128 else 0)
    head_vif_info ⟨251#u8⟩ (some ⟨BitVec.ofNat 8 code⟩) next
      ⦃ gives (quantity.labels, quantity.units, quantity.baseExponent + index.val, 0) ⦄ := by
  dsimp only
  rw [ProductionVifMetadataPath.alternate_head_dispatch]
  cases quantity <;> simp only [Quantity.width] at index <;> fin_cases index <;> cases continues
  all_goals
    simp +decide [Quantity.firstCode, Quantity.baseExponent, Quantity.labels, Quantity.units,
      proof_alternate_head, proof_alternate_head_0, proof_alternate_head_1, proof_alternate_head_3,
      mask_literal, lift, bind_ok, gives, metadata, Array.val_to_slice, Array.make_val,
      UScalar.lt_equiv, spec_ok]

#print axioms annex_b_alternate_head

def valueMetadata (value : ValueInformation) :=
  (value.head_labels.val, value.head_units.val.map (fun u => (u.name, u.exponent.val)),
    value.decimal_scale_exponent.val, value.decimal_offset_exponent.val)

private theorem option_try : OptionTryLaw := by
  constructor
  · intro item
    cases item <;> rfl
  · simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.intrinsics.assume, TrustedRustStdModel.assume, TrustedRustStdModel.option_never_discriminant_zero]

theorem single_selector_metadata (byte : U8) (extension : Slice U8) (single : extension.val = [byte])
    (expected : List ValueLabel × List (UnitName × Int) × Int × Int)
    (head : head_vif_info ⟨251#u8⟩ (some byte) none ⦃ gives expected ⦄) :
    convert ⟨⟨251#u8⟩, some extension, none⟩ ⦃ result => match result with
      | .Ok value => valueMetadata value = expected ∧ value.orthogonal.val = []
      | .Err _ => False ⦄ := by
  have copied : CopiedLaw := by intro item; cases item <;> rfl
  have peek := prefix_exact (fun _ => rfl) copied (some extension)
  simp only [Option.getD_some, single, List.head?_cons, List.getElem?_cons_succ, List.getElem?_nil] at peek
  obtain ⟨chain, split, tail⟩ := orthogonal_exact ProductionHeaderStd.split_exact option_try
    .AlternateVIFExtension (some extension)
  have empty : chain.val = [] := by simpa [orthogonalBytes, orthogonalDrop, single] using tail
  have kind : codingOf (251#u8).val = .AlternateVIFExtension := by simp [codingOf]
  simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
    coding_exact, kind, core.option.Option.Insts.CoreCloneClone.clone,
    ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone,
    bind_ok, peek, ValueInformationField.Insts.CoreCloneClone.clone, lift, proof_missing_first,
    core.option.Option.is_some, core.option.Option.is_none]
  cases lookup : head_vif_info ⟨251#u8⟩ (some byte) none with
  | div => simp [lookup] at head
  | vis _ _ => simp [lookup] at head
  | ret outcome =>
    rw [lookup, spec_ok] at head
    cases outcome with
    | Err _ => contradiction
    | Ok row =>
      simpa [core.clone.impls.CloneU8.clone, lookup, core.result.Result.Insts.CoreOpsTry.branch,
        split, core.slice.Slice.is_empty, empty, valueMetadata, gives, metadata, spec_ok] using head

theorem annex_b_value_information (quantity : Quantity) (index : Fin quantity.width)
    (extension : Slice U8) (wire : extension.val = [⟨BitVec.ofNat 8 (quantity.firstCode + index.val)⟩]) :
    convert ⟨⟨251#u8⟩, some extension, none⟩ ⦃ result => match result with
      | .Ok value => valueMetadata value =
          (quantity.labels, quantity.units, quantity.baseExponent + index.val, 0) ∧ value.orthogonal.val = []
      | .Err _ => False ⦄ := by
  apply single_selector_metadata _ extension wire
  simpa using annex_b_alternate_head quantity index false none

#print axioms annex_b_value_information
#print axioms single_selector_metadata

end OmsAlternateQuantityRows
