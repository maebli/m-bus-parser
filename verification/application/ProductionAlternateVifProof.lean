import VifMetadataOnFormat
import PrimaryHeadTotal
import Mathlib.Tactic.FinCases

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionPrimaryVif

namespace ProductionAlternateVif

private def row (label : ValueLabel) (units : List value_information.Unit) (scale : Int) : Metadata :=
  ([label], units, scale)

def alternate (code : Nat) : Metadata :=
  let step : Int := code % 4
  let pair : Int := code % 2
  match code with
  | 0 | 1 => row .Energy [one .Watt, one .Hour] (5 + pair)
  | 2 | 3 => row .ReactiveEnergy [one .ReactiveWatt, one .Hour] (3 + pair)
  | 4 | 5 => row .ApparentEnergy [one .ApparentWatt, one .Hour] (3 + pair)
  | 6 => row .CoefficientOfPerformance [] (-1)
  | 8 | 9 => row .Energy [one .Joul] (8 + pair)
  | 12 | 13 | 14 | 15 => row .Energy [one .Calorie] (5 + step)
  | 16 | 17 => row .Volume [cubicMeter] (2 + pair)
  | 20 | 21 | 22 | 23 => row .ReactivePower [one .ReactiveWatt] step
  | 24 | 25 => row .Mass [one .Tonne] (2 + pair)
  | 26 | 27 => row .RelativeHumidity [one .Percent] (pair - 1)
  | 32 | 33 => row .Volume [⟨.Feet, 3#i32⟩] (-pair)
  | 35 => row .PhaseItoU [one .Degree] (-1)
  | 40 | 41 => row .Power [one .Watt] (5 + pair)
  | 42 => row .PhaseUtoU [one .Degree] (-1)
  | 43 => row .PhaseUtoI [one .Degree] (-1)
  | 44 | 45 | 46 | 47 => row .Frequency [one .Hertz] (step - 3)
  | 48 | 49 => row .Power [one .Joul, per .Hour] (8 + pair)
  | 52 | 53 | 54 | 55 => row .ApparentPower [one .ApparentWatt] step
  | 104 => row .ResultingRatingFactor [one .HCAUnit] 0
  | 105 => row .ThermalOutputRatingFactor [one .HCAUnit] 0
  | 106 => row .ThermalCouplingRatingFactorOverall [one .HCAUnit] 0
  | 107 => row .ThermalCouplingRatingRoomSide [one .HCAUnit] 0
  | 108 => row .ThermalCouplingRatingFactorHeatingSide [one .HCAUnit] 0
  | 109 => row .LowTemperatureRatingFactor [one .HCAUnit] 0
  | 110 => row .DisplayOutputScalingFactor [one .HCAUnit] 0
  | _ =>
    if 88 ≤ code && code < 104 then
      let label := match code / 4 with
        | 22 => ValueLabel.FlowTemperature
        | 23 => .ReturnTemperature
        | 24 => .TemperatureDifference
        | _ => .ExternalTemperature
      row label [one .Fahrenheit] (step - 3)
    else if 112 ≤ code && code < 120 then
      row .ColdWarmTemperatureLimit [one (if code < 116 then .Fahrenheit else .Celsius)] (step - 3)
    else if 120 ≤ code && code < 128 then
      row .CumulativeMaximumOfActivePower [one .Watt] ((code % 8 : Nat) - (3 : Int))
    else row .Reserved [] 0

private def observed (result : core.result.Result VifInfo DataInformationError) (metadata : Metadata) : Prop :=
  match result with
  | .Err _ => False
  | .Ok info => (info.labels.val, info.units.val, info.scale.val) = metadata ∧ info.offset.val = 0

private theorem literal_val (bits : BitVec 8) : (⟨bits⟩ : U8).val = bits.toNat := rfl

private theorem mask_literal (bits : BitVec 8) : (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedSimpArgs false in
theorem alternate_head (selector : U8) (next : Option U8) :
    head_vif_info ⟨251#u8⟩ (some selector) next ⦃ fun result => observed result (alternate (selector.val % 128)) ⦄ := by
  rw [ProductionVifMetadataPath.alternate_head_dispatch]
  obtain ⟨⟨raw⟩⟩ := selector
  change Fin 256 at raw
  fin_cases raw
  all_goals simp +decide [proof_alternate_head, proof_alternate_head_0, proof_alternate_head_1,
    proof_alternate_head_2, proof_alternate_head_3, mask_literal, lift, bind_ok, observed,
    alternate, row, one, per, cubicMeter, literal_val, VifInfo.EMPTY, Array.val_to_slice, Array.make_val,
    UScalar.lt_equiv, spec_ok]

theorem missing_selector (next : Option U8) :
    head_vif_info ⟨251#u8⟩ none next = ok (.Ok VifInfo.EMPTY) := by
  rw [ProductionVifMetadataPath.alternate_head_dispatch]
  rfl

#print axioms alternate_head
#print axioms missing_selector

end ProductionAlternateVif
