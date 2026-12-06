import ProductionFixedIntegerProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionNarrowInteger

namespace ProductionIntegerPublic

theorem variable_body (input : Slice U8) (width : Usize) (order : Bool)
    (bounded : width.val ≤ 64) :
    DataFieldCoding.proof_variable_integer input width order ⦃ agrees input.val width.val 1 order ⦄ := by
  unfold DataFieldCoding.proof_variable_integer
  step as ⟨last, lastVal⟩
  have endAt : last.val = width.val + 1 := by simp [lastVal, Nat.add_comm]
  have interval : 1#usize ≤ last := by change 1 ≤ last.val; omega
  by_cases fits : width.val + 1 ≤ input.val.length
  · have full : last ≤ input.length := by change last.val ≤ input.val.length; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, interval, full,
      and_self, ↓reduceIte, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    let segment : Slice U8 := .from (input.val.slice 1 last.val) (by scalar_tac)
    have segmentBytes : segment.val = (input.val.drop 1).take width.val := by simp [segment, List.slice, endAt]
    have size : segment.val.length = width.val := by rw [segmentBytes]; simp; omega
    apply spec_bind (fixedBody segment width order)
    intro result checked
    simp only [agrees, Nat.add_zero, size, Nat.le_refl, ↓reduceIte, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq size)] at checked
    cases result with
    | Err e => contradiction
    | Ok d =>
      obtain ⟨used, value⟩ := checked
      step as ⟨consumed, increased⟩
      simp [agrees, fits, increased, used, value, segmentBytes]
  · have missing : ¬ last ≤ input.length := by change ¬ last.val ≤ input.val.length; omega
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, missing,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, agrees, fits, spec_ok]

end ProductionIntegerPublic
