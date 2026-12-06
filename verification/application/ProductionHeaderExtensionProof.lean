import ProductionRawHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information

noncomputable section
namespace ProductionHeaderExtension

abbrev difParse := DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
abbrev vifParse := ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
abbrev headerParse := RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from

private theorem bind_returned {α β : Type} {act : Result α} {thenAct : α → Result β} {val : β}
    (returned : Std.bind act thenAct = ok val) : ∃ x, act = ok x ∧ thenAct x = ok val := by
  cases act with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis effect continuation => simp at returned
  | div => simp at returned

private theorem sum_nonzero {index length : Usize} (sum : index + 1#usize = ok length) :
    0 < length.val := by
  have exactSum := UScalar.add_equiv index 1#usize
  rw [sum] at exactSum
  have exactLength : length.val = index.val + (1#usize).val := exactSum.2.1
  have one : (1#usize).val = 1 := rfl
  omega

theorem vife_bound (data : Slice U8) (extensions : ValueInformationFieldExtensions)
    (returned : ValueInformationFieldExtensions.new data = ok (.Ok extensions)) :
    0 < extensions.val.length ∧ extensions.val.length ≤ 10 := by
  unfold ValueInformationFieldExtensions.new at returned
  obtain ⟨_, _, afterIter⟩ := bind_returned returned
  obtain ⟨_, _, afterLimit⟩ := bind_returned afterIter
  obtain ⟨_, _, afterTake⟩ := bind_returned afterLimit
  obtain ⟨⟨position, _⟩, _, afterPosition⟩ := bind_returned afterTake
  cases position with
  | none =>
    dsimp only at afterPosition
    split at afterPosition <;> simp at afterPosition
  | some index =>
    dsimp only at afterPosition
    obtain ⟨length, summed, afterLength⟩ := bind_returned afterPosition
    simp only [MAX_VIFE_RECORDS] at afterLength
    by_cases tooLong : 10 < length.val
    · simp [tooLong] at afterLength
    by_cases available : length.val ≤ data.val.length
    · have matched := sum_nonzero summed
      simp [tooLong, available, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at afterLength
      subst extensions
      simp [available, matched, Nat.le_of_not_gt tooLong]
    · simp [tooLong, available, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at afterLength

theorem dif_block_bound (data : Slice U8) (block : DataInformationBlock)
    (returned : difParse data = ok (.Ok block)) :
    ProductionRawHeader.extSize block.data_information_field_extension ≤ 10 := by
  unfold difParse DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from at returned
  obtain ⟨head, _, found⟩ := bind_returned returned
  cases head with
  | none => simp at found
  | some pair =>
    rcases pair with ⟨_, tail⟩
    obtain ⟨_, _, afterDif⟩ := bind_returned found
    obtain ⟨hasExtension, _, afterExtension⟩ := bind_returned afterDif
    cases hasExtension with
    | false =>
      simp at afterExtension
      subst block
      simp [ProductionRawHeader.extSize]
    | true =>
      simp only [ite_true] at afterExtension
      obtain ⟨_, _, afterIter⟩ := bind_returned afterExtension
      obtain ⟨_, _, afterTake⟩ := bind_returned afterIter
      obtain ⟨_, _, afterCount⟩ := bind_returned afterTake
      obtain ⟨offset, _, afterOffset⟩ := bind_returned afterCount
      simp only [MAXIMUM_DATA_INFORMATION_EXTENSIONS] at afterOffset
      by_cases tooLong : 10 < offset.val
      · simp [tooLong] at afterOffset
      by_cases available : offset.val ≤ tail.val.length
      · simp [tooLong, available, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
          DataInformationFieldExtensions.new, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at afterOffset
        subst block
        simp [ProductionRawHeader.extSize, available, Nat.le_of_not_gt tooLong]
      · simp [tooLong, available, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at afterOffset

local macro "peel_opt " h:ident " as " item:ident next:ident : tactic =>
  `(tactic|
    (obtain ⟨(_ | $item), _, $next⟩ := bind_returned $h
     · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at $next:ident
     simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $next:ident))

local macro "peel_rust " h:ident " as " item:ident result:ident next:ident : tactic =>
  `(tactic|
    (obtain ⟨($item | _), $result, $next⟩ := bind_returned $h
     swap
     · simp [core.result.Result.Insts.CoreOpsTry.branch,
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at $next:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $next:ident))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem vif_block_bound (data : Slice U8) (block : ValueInformationBlock)
    (returned : vifParse data = ok (.Ok block)) :
    ProductionRawHeader.extSize block.value_information_extension ≤ 10 := by
  unfold vifParse ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from at returned
  peel_opt returned as wire afterFirst
  obtain ⟨vif, _, afterField⟩ := bind_returned afterFirst
  first
  | obtain ⟨hasExtension, _, afterExtension⟩ := bind_returned (act := vif.has_extension) afterField
    cases hasExtension with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at afterExtension
      obtain ⟨ascii, _, afterAscii⟩ := bind_returned afterExtension
      cases ascii with
      | false =>
        simp at afterAscii
        subst block
        simp [ProductionRawHeader.extSize]
      | true =>
        simp only [ite_true] at afterAscii
        peel_opt afterAscii as bytes afterSlice
        peel_rust afterSlice as text textDecoded afterText
        simp at afterText
        subst block
        simp [ProductionRawHeader.extSize]
    | true =>
      simp only [ite_true] at afterExtension
      peel_opt afterExtension as bytes afterSlice
      peel_rust afterSlice as extensions decoded afterExtensions
      have bound := (vife_bound bytes extensions decoded).2
      obtain ⟨_, _, afterLen⟩ := bind_returned afterExtensions
      obtain ⟨_, _, afterOffset⟩ := bind_returned afterLen
      obtain ⟨ascii, _, afterAscii⟩ := bind_returned afterOffset
      cases ascii with
      | false =>
        simp at afterAscii
        subst block
        exact bound
      | true =>
        simp only [ite_true] at afterAscii
        peel_opt afterAscii as textBytes afterSlice
        peel_rust afterSlice as text textDecoded afterText
        simp at afterText
        subst block
        exact bound
  | obtain ⟨ascii, _, afterAscii⟩ := bind_returned (act := vif.value_information_contains_ascii) afterField
    cases ascii with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at afterAscii
      obtain ⟨hasExtension, _, afterExtension⟩ := bind_returned afterAscii
      cases hasExtension with
      | false =>
        simp at afterExtension
        subst block
        simp [ProductionRawHeader.extSize]
      | true =>
        simp only [ite_true] at afterExtension
        peel_opt afterExtension as bytes afterSlice
        peel_rust afterSlice as extensions decoded afterExtensions
        have bound := (vife_bound bytes extensions decoded).2
        simp at afterExtensions
        subst block
        exact bound
    | true =>
      simp only [ite_true] at afterAscii
      peel_opt afterAscii as textBytes afterSlice
      peel_rust afterSlice as text textDecoded afterText
      obtain ⟨_, _, afterLength⟩ := bind_returned afterText
      obtain ⟨_, _, afterWidth⟩ := bind_returned afterLength
      obtain ⟨_, _, afterOffset⟩ := bind_returned afterWidth
      obtain ⟨hasExtension, _, afterExtension⟩ := bind_returned afterOffset
      cases hasExtension with
      | false =>
        simp at afterExtension
        subst block
        simp [ProductionRawHeader.extSize]
      | true =>
        simp only [ite_true] at afterExtension
        peel_opt afterExtension as bytes afterSlice
        peel_rust afterSlice as extensions decoded afterExtensions
        have bound := (vife_bound bytes extensions decoded).2
        simp at afterExtensions
        subst block
        exact bound

theorem raw_dif_and_extension_bounds (data : Slice U8) (raw : RawDataRecordHeader)
    (returned : headerParse data = ok (.Ok raw)) :
    difParse data = ok (.Ok raw.data_information_block) ∧
      ProductionRawHeader.extSize raw.data_information_block.data_information_field_extension ≤ 10 ∧
      (∀ vif, raw.value_information_block = some vif → ProductionRawHeader.extSize vif.value_information_extension ≤ 10) := by
  unfold headerParse RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from at returned
  obtain ⟨dibOutcome, difDecoded, afterDif⟩ := bind_returned returned
  cases dibOutcome with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from] at afterDif
  | Ok dib =>
    have dibBound := dif_block_bound data dib difDecoded
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at afterDif
    obtain ⟨offset, _, afterOffset⟩ := bind_returned afterDif
    obtain ⟨special, _, afterSpecial⟩ := bind_returned afterOffset
    cases special with
    | true =>
      simp at afterSpecial
      subst raw
      simp [difDecoded, dibBound]
    | false =>
      by_cases enough : offset.val ≤ data.val.length
      · simp [enough, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
          core.option.Option.ok_or] at afterSpecial
        obtain ⟨vibOutcome, vifDecoded, afterVif⟩ := bind_returned afterSpecial
        cases vibOutcome with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from] at afterVif
        | Ok vib =>
          have vibBound := vif_block_bound _ vib vifDecoded
          simp at afterVif
          subst raw
          simp [difDecoded, dibBound, vibBound]
      · simp [enough, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
          core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at afterSpecial

theorem raw_extension_bounds (data : Slice U8) (raw : RawDataRecordHeader)
    (returned : headerParse data = ok (.Ok raw)) :
    ProductionRawHeader.extSize raw.data_information_block.data_information_field_extension ≤ 10 ∧
      (∀ vif, raw.value_information_block = some vif → ProductionRawHeader.extSize vif.value_information_extension ≤ 10) :=
  (raw_dif_and_extension_bounds data raw returned).2

theorem returned_header_size (len : ProductionRawHeader.ExactSizeLen) (first : ProductionRawHeader.SliceFirst)
    (data : Slice U8) (raw : RawDataRecordHeader) (returned : headerParse data = ok (.Ok raw)) :
    raw.get_size ⦃ size => 0 < size.val ∧ size.val ≤ 278 ⦄ := by
  obtain ⟨dif, vif⟩ := raw_extension_bounds data raw returned
  exact ProductionRawHeader.decoded_positive len first raw dif vif

#print axioms vif_block_bound
#print axioms raw_extension_bounds
#print axioms returned_header_size

#print axioms vife_bound
#print axioms dif_block_bound

end ProductionHeaderExtension
