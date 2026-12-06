import ProductionFormatAValidatorSpec
import FormatAValidatorCoreProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer ProductionFormatABlockLayout
open ProductionFormatAValidatorSpec FormatAValidationMath

namespace ActualFormatAValidator

open scoped Classical in
private theorem eligible_head (data : Slice U8) (long : 12 ≤ data.val.length) :
    checkBlock WirelessCrc.checksum (data.val.take 12) =
      if matchesCrc WirelessCrc.checksum (data.val.take 10) ((data.val.drop 10).take 2)
      then some () else none := by
  have headPartition : data.val.take 12 = data.val.take 10 ++ (data.val.drop 10).take 2 := by
    rw [List.take_drop]
    simpa [List.take_take] using (List.take_append_drop 10 (data.val.take 12)).symm
  have two : ((data.val.drop 10).take 2).length = 2 := by simp; omega
  rw [headPartition]
  simp [checkBlock, matchesCrc, two]

theorem refines_eligible (splitLast : SplitLastChunkLaw) (noneResidual : residual Unit none = ok none)
    (data : Slice U8) : refinesEligible WirelessCrc.checksum data := by
  intro declared head geometry
  have long : 12 ≤ data.val.length := by
    obtain ⟨enough, exactLength⟩ := geometry
    rw [exactLength, ProductionFormatA.wireSize]
    omega
  have minimum : 10 ≤ declared.val + 1 := by have := geometry.1; omega
  have size : data.val.length = FormatAValidationMath.wireSize (declared.val + 1) := geometry.2
  have first : data.val[0]! = declared := by
    cases wire : data.val with
    | nil => simp [wire] at head
    | cons first rest => simpa [wire] using head
  have eligible : validateCompatible WirelessCrc.checksum data.val = validateEligible WirelessCrc.checksum data.val := by
    rw [validateCompatible, ite_eq_left long, validateEligible]
    by_cases good : matchesCrc WirelessCrc.checksum (data.val.take 10) ((data.val.drop 10).take 2)
    · simp [good, first, minimum, size, eligible_head data long]
    · simp [good, eligible_head data long]
  have checked := compatible_correct splitLast noneResidual data
  rw [eligible] at checked
  generalize returned : validate_format_a_header data = value at checked ⊢
  cases value with
  | ret outcome => exact congrArg ok ((spec_ok outcome).mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | div => exact False.elim (spec_div.mp checked)

theorem strict_exact (data : Slice U8) (output : Option FormatAFrame)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (noneFrame : residual FormatAFrame none = ok none)
    (noneUnit : residual Unit none = ok none) (splitLast : SplitLastChunkLaw) :
    FormatAFrame.new_strict data = ok output ↔
      match output with
      | none => ¬ accepted WirelessCrc.checksum data.val
      | some frame => accepted WirelessCrc.checksum data.val ∧ frame.data = data ∧
          frame.length.val = data.val[0]!.val + 1 :=
  strict_en13757_exact_if_refines data output first noneFrame
    (refines_eligible splitLast noneUnit data)

theorem strict_returns (data : Slice U8)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (noneFrame : residual FormatAFrame none = ok none)
    (noneUnit : residual Unit none = ok none) (splitLast : SplitLastChunkLaw) :
    ∃ output, FormatAFrame.new_strict data = ok output := by
  have checked := ProductionFormatA.strict_correct data (validateEligible WirelessCrc.checksum data.val)
    first noneFrame (fun ⟨declared, head, geometry⟩ => refines_eligible splitLast noneUnit data declared head geometry)
  generalize returned : FormatAFrame.new_strict data = value at checked ⊢
  cases value with
  | ret value => exact ⟨value, rfl⟩
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | div => exact False.elim (spec_div.mp checked)

#print axioms strict_returns
#print axioms strict_exact

end ActualFormatAValidator
