import ProductionPrimaryVif
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information

namespace ProductionPrimaryVif

abbrev Metadata := List ValueLabel × List value_information.Unit × Int

def one (symbol : UnitName) : value_information.Unit := ⟨symbol, 1#i32⟩
def per (symbol : UnitName) : value_information.Unit := ⟨symbol, (-1)#i32⟩
def cubicMeter : value_information.Unit := ⟨.Meter, 3#i32⟩

def durationUnit (index : Nat) : value_information.Unit :=
  one (match index % 4 with
    | 0 => .Second
    | 1 => .Minute
    | 2 => .Hour
    | _ => .Day)

def ordinary (code : Nat) : Metadata :=
  let n : Int := code % 8
  let m : Int := code % 4
  if code < 88 then
    match code / 8 with
    | 0 => ([.Energy], [one .Watt, one .Hour], n - 3)
    | 1 => ([.Energy], [one .Joul], n)
    | 2 => ([.Volume], [cubicMeter], n - 6)
    | 3 => ([.Mass], [one .Kilogram], n - 3)
    | 4 => ([if code / 4 = 8 then .OnTime else .OperatingTime], [durationUnit code], 0)
    | 5 => ([.Power], [one .Watt], n - 3)
    | 6 => ([.Power], [one .Joul, per .Hour], n)
    | 7 => ([.VolumeFlow], [cubicMeter, per .Hour], n - 6)
    | 8 => ([.VolumeFlow], [cubicMeter, per .Minute], n - 7)
    | 9 => ([.VolumeFlow], [cubicMeter, per .Second], n - 9)
    | _ => ([.MassFlow], [one .Kilogram, per .Hour], n - 3)
  else if code < 108 then
    match code / 4 with
    | 22 => ([.FlowTemperature], [one .Celsius], m - 3)
    | 23 => ([.ReturnTemperature], [one .Celsius], m - 3)
    | 24 => ([.TemperatureDifference], [one .Kelvin], m - 3)
    | 25 => ([.ExternalTemperature], [one .Celsius], m - 3)
    | _ => ([.Pressure], [one .Bar], m - 3)
  else
    match code with
    | 108 => ([.Date], [], 0)
    | 109 => ([.DateTime], [], 0)
    | 110 => ([.DimensionlessHCA], [], 0)
    | 120 => ([.FabricationNumber], [], 0)
    | 121 => ([.EnhancedIdentification], [], 0)
    | 122 => ([.Address], [], 0)
    | _ => ([if code / 4 = 28 then .AveragingDuration else .ActualityDuration], [durationUnit code], 0)

def admits (byte : U8) : Prop := byte.val % 128 < 123 ∧ byte.val % 128 ≠ 111

def agrees (code : Nat) (info : VifInfo) : Prop :=
  (info.labels.val, info.units.val, info.scale.val) = ordinary code ∧ info.offset.val = 0

private theorem cast_u8 (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  have h : (byte.val : Int) ≤ IScalar.max .Isize := by scalar_tac
  exact (spec_ok (UScalar.hcast .Isize byte)).mp (UScalar.hcast_inBounds_spec .Isize byte h)

private theorem literal_val (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := rfl

private theorem mask_literal (left right : BitVec 8) :
    (⟨left⟩ : U8) &&& (⟨right⟩ : U8) = ⟨left &&& right⟩ := rfl

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem primary_table (byte : U8) (supported : admits byte) (first second : Option U8) :
    head_vif_info ⟨byte⟩ first second ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok info => agrees (byte.val % 128) info ⦄ := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw
  all_goals simp +decide [admits] at supported
  all_goals
    simp +decide [head_vif_info, ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from,
      proof_primary_vif, proof_primary_integral, proof_primary_running_time, proof_primary_power,
      proof_primary_flow, proof_primary_temperature, proof_primary_parameters, lift, UScalar.le_equiv,
      VifInfo.EMPTY, mask_literal, literal_val, Array.val_to_slice, Array.make_val, cast_u8, agrees, ordinary, one, per, cubicMeter, durationUnit, spec_ok]
  all_goals
    first
    | rfl
    | (split <;>
        simp_all +decide [Array.val_to_slice, Array.make_val, literal_val, UScalar.val_and, spec_ok] <;> done)
    | (step <;> first
      | (simp [agrees, ordinary, one, per, cubicMeter, durationUnit, Array.val_to_slice, Array.make_val, cast_u8, literal_val, *]; done)
      | (simp +decide [cast_u8, UScalar.val_and, literal_val, *]; scalar_tac))

private abbrev classifier := ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from

set_option maxHeartbeats 2500000 in
private theorem primary_family (byte : U8) (supported : admits byte) : classifier ⟨byte⟩ = ok .Primary := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> simp +decide [admits] at supported
  all_goals simp +decide [classifier, ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from]

def publicAgrees (code : Nat) (information : ValueInformation) : Prop :=
  (information.head_labels.val, information.head_units.val, information.decimal_scale_exponent.val) = ordinary code ∧
  information.decimal_offset_exponent.val = 0 ∧ information.orthogonal.val = []

theorem without_extensions (byte : U8) (supported : admits byte) :
    ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from
      ⟨⟨byte⟩, none, none⟩ ⦃ result => match result with
        | .Err _ => False
        | .Ok decoded => publicAgrees (byte.val % 128) decoded ⦄ := by
  unfold ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from
  simp only [primary_family byte supported, bind_ok, core.option.Option.Insts.CoreCloneClone.clone,
    proof_vif_prefix, core.option.Option.is_some, core.option.Option.is_none, proof_missing_first,
    Bool.false_eq_true, ite_false, ValueInformationField.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU8.clone, lift]
  apply spec_bind (primary_table byte supported none none)
  intro result agreed
  cases result with
  | Err error => exact False.elim agreed
  | Ok info =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, orthogonal_chain, lift,
      core.option.Option.unwrap_or, Array.val_to_slice, Std.Array.empty, core.slice.Slice.is_empty,
      publicAgrees, agrees, spec_ok] at agreed ⊢
    exact agreed

theorem extension_requirement (coding : ValueInformationCoding) (present missing : Bool) :
    proof_missing_first coding present missing = ok
      (match coding with
       | .MainVIFExtension | .AlternateVIFExtension => present && missing
       | _ => false) := by
  cases coding <;> cases present <;> cases missing <;> simp [proof_missing_first]

#print axioms extension_requirement
#print axioms without_extensions

#print axioms primary_table

end ProductionPrimaryVif
