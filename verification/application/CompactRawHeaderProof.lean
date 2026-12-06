import DibOnExpand
import HeaderExtensionOnExpand

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionHeaderExtension

def VibReturns : Prop := ∀ data : Slice U8, ∃ result, vifParse data = ok result

private theorem result_exists {α : Type} {program : Result α} {post : α → Prop}
    (checked : spec program post) : ∃ value, program = ok value := by
  cases program with
  | ret value => exact ⟨value, rfl⟩
  | vis e k => exact False.elim ((spec_vis e k).mp checked)
  | div => exact False.elim (spec_div.mp checked)

theorem raw_parse_returns
    (split : ∀ data : Slice U8, m_bus_application_layer.core.slice.Slice.split_first data
      ⦃ ProductionDib.splitAgrees data.val ⦄)
    (count : ProductionDib.CountLaw) (length : ProductionRawHeader.ExactSizeLen)
    (vib : VibReturns) (data : Slice U8) :
    ∃ result, headerParse data = ok result := by
  obtain ⟨decoded, dibRun⟩ := result_exists (ProductionDib.header_correct data (split data) count)
  unfold headerParse RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from
  change DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data = ok decoded at dibRun
  rw [dibRun, bind_ok]
  cases decoded with
  | Err error =>
    exact ⟨.Err (.DataInformationError error), by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        DataRecordError.Insts.CoreConvertFromDataInformationError.from]⟩
  | Ok dib =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have bounded := dif_block_bound data dib dibRun
    have fits : ProductionRawHeader.difSize dib ≤ Usize.max := by
      have usize : 11 ≤ Usize.max := by scalar_tac
      unfold ProductionRawHeader.difSize
      omega
    obtain ⟨offset, offsetRun⟩ := result_exists (ProductionRawHeader.dif_size_exact length dib fits)
    rw [offsetRun, bind_ok]
    unfold DataInformationField.is_special_function
    simp only [lift, bind_ok]
    split
    · exact ⟨_, rfl⟩
    · by_cases within : offset.val ≤ data.val.length
      · have getSuffix :
            core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data ⟨offset⟩ =
              ok (some (data.drop offset)) := by
          change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨offset⟩ data = _
          unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
          rw [ite_eq_left within]
        obtain ⟨result, vibRun⟩ := vib (data.drop offset)
        cases result with
        | Err error =>
          exact ⟨.Err (.DataInformationError error), by
            simp [getSuffix, vibRun, core.option.Option.ok_or,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              DataRecordError.Insts.CoreConvertFromDataInformationError.from]⟩
        | Ok block =>
          exact ⟨.Ok ⟨dib, some block⟩, by simp [getSuffix, vibRun, core.option.Option.ok_or]⟩
      · exact ⟨.Err .InsufficientData, by
          simp [within, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
            core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]⟩

theorem raw_size_returns (length : ProductionRawHeader.ExactSizeLen) (first : ProductionRawHeader.SliceFirst)
    (data : Slice U8) (raw : RawDataRecordHeader) (decoded : headerParse data = ok (.Ok raw)) :
    ∃ size, raw.get_size = ok size :=
  result_exists (returned_header_size length first data raw decoded)

#print axioms raw_parse_returns
#print axioms raw_size_returns

end ProductionHeaderExtension
