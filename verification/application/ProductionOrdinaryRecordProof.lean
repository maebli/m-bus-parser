import RawParseOnIterator
import ProductionRecordVifProof
import VifOnNumeric

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open m_bus_application_layer.data_record m_bus_application_layer.variable_user_data
open ProductionHeaderExtension ProductionMetadataIterator ProductionRecordIterator
open ProductionVifMetadataPath ProductionRecordVif

namespace ProductionOrdinaryRecord

private theorem split_agrees (split : SplitFirstLaw) (data : Slice U8) :
    core.slice.Slice.split_first data ⦃ ProductionDib.splitAgrees data.val ⦄ := by
  rw [split data]
  cases wire : data.val <;> simp [ProductionDib.splitAgrees, spec_ok, wire]

private theorem dib_head (split : SplitFirstLaw) (count : ProductionDib.CountLaw)
    (data : Slice U8) (dib : DataInformationBlock) (returned : difParse data = ok (.Ok dib)) :
    data.val.head? = some dib.data_information_field.data := by
  have exactDib := ProductionDib.header_correct data (split_agrees split data) count
  change difParse data ⦃ ProductionDib.headerAgrees 10 data.val ⦄ at exactDib
  rw [returned, spec_ok] at exactDib
  cases wire : data.val with
  | nil => simp [ProductionDib.headerAgrees, wire] at exactDib
  | cons head tail =>
    simp only [wire, ProductionDib.headerAgrees] at exactDib
    split at exactDib
    · cases exactDib
      rfl
    · split at exactDib
      · contradiction
      · split at exactDib
        · contradiction
        · rcases dib with ⟨field, (_ | extension)⟩
          · contradiction
          · exact (congrArg some exactDib.1).symm

private theorem bind_returned {α β : Type} {act : Result α} {thenAct : α → Result β} {val : β}
    (returned : Std.bind act thenAct = ok val) : ∃ x, act = ok x ∧ thenAct x = ok val := by
  cases act with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis _ _ => simp at returned
  | div => simp at returned

private theorem ordinary_has_vif (split : SplitFirstLaw) (count : ProductionDib.CountLaw)
    (data : Slice U8) (first : U8) (byte : data.val.head? = some first)
    (ordinary : first.val % 16 ≠ 15)
    (raw : RawDataRecordHeader) (returned : headerParse data = ok (.Ok raw)) :
    ∃ vib, raw.value_information_block = some vib := by
  unfold headerParse RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from at returned
  obtain ⟨outcome, ranDif, continuation⟩ := bind_returned returned
  cases outcome with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from] at continuation
  | Ok dib =>
    have start := dib_head split count data dib ranDif
    have code : dib.data_information_field.data = first := by rw [byte] at start; exact (Option.some.inj start).symm
    have ordinaryField : dib.data_information_field.is_special_function = ok false := by
      have notEscape : dib.data_information_field.data &&& 15#u8 ≠ 15#u8 := by
        rw [code]
        intro eq
        apply ordinary
        have masked := congrArg UScalar.val eq
        change first.val &&& 15 = 15 at masked
        exact (Nat.and_two_pow_sub_one_eq_mod first.val 4).symm.trans masked
      simp [DataInformationField.is_special_function, lift, notEscape]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at continuation
    obtain ⟨offset, _, afterSize⟩ := bind_returned continuation
    rw [ordinaryField, bind_ok] at afterSize
    simp only [Bool.false_eq_true, ite_false] at afterSize
    by_cases within : offset.val ≤ data.val.length
    · simp [within, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        core.option.Option.ok_or] at afterSize
      obtain ⟨decoded, _, afterVib⟩ := bind_returned afterSize
      cases decoded with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          DataRecordError.Insts.CoreConvertFromDataInformationError.from] at afterVib
      | Ok vib =>
        simp at afterVib
        subst raw
        exact ⟨vib, rfl⟩
    · simp [within, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at afterSize

def DecodedStep (state : DataRecords) (entry : Option Item × DataRecords) : Prop :=
  (∃ error, headerParse (state.data.drop state.offset) = ok (.Err error) ∧
      StepResult state (.Err error) (state.data.drop state.offset).len entry) ∨
    ∃ raw vib size, headerParse (state.data.drop state.offset) = ok (.Ok raw) ∧
      raw.value_information_block = some vib ∧ size.val = ProductionRawHeader.rawSize raw ∧
      OrdinaryStepResult state raw vib size entry

theorem next_decoded
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (count : ProductionDib.CountLaw) (difLen : ProductionRawHeader.ExactSizeLen)
    (scan : ProductionVifWire.StandardScan) (ascii : ProductionVifWire.AsciiLaw)
    (vifLen : ProductionVifWire.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (state : DataRecords) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15) :
    next state ⦃ DecodedStep state ⦄ := by
  let input := state.data.drop state.offset
  obtain ⟨rawResult, parsed⟩ := raw_parse_returns (split_agrees splitFirst) count difLen
    (ProductionVifWire.raw_vif_returns firstByte scan ascii vifLen) input
  cases rawResult with
  | Err error =>
    have rejected := ProductionConsumption.raw_error input state.msb_first 0#usize error parsed
    apply spec_mono (error_recovery state inside ordinary _ _ rejected)
    intro entry stepped
    exact Or.inl ⟨error, parsed, stepped⟩
  | Ok raw =>
    have first : input.val.head? = some state.data.val[state.offset.val] := by
      simp only [input, Slice.drop, Slice.from_val]
      rw [List.head?_drop, List.getElem?_eq_getElem inside]
    obtain ⟨vib, present⟩ := ordinary_has_vif splitFirst count input _ first ordinary raw parsed
    obtain ⟨dife, vife⟩ := raw_extension_bounds input raw parsed
    have bound := ProductionRawHeader.decoded_bound raw dife vife
    have machineBound : 278 ≤ Usize.max := by scalar_tac
    have sized := ProductionRawHeader.raw_exact difLen firstByte raw (bound.trans machineBound)
    cases returned : raw.get_size with
    | div => simp [returned] at sized
    | vis _ _ => simp [returned] at sized
    | ret size =>
      rw [returned, spec_ok] at sized
      apply spec_mono (ordinary_step_returns split empty firstByte copied splitFirst optionTry branch
        splitLabel optionLabel state inside ordinary raw vib size parsed present returned)
      intro entry stepped
      exact Or.inr ⟨raw, vib, size, parsed, present, sized.1, stepped⟩

theorem read_first_decoded
    (split : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (count : ProductionDib.CountLaw) (difLen : ProductionRawHeader.ExactSizeLen)
    (scan : ProductionVifWire.StandardScan) (ascii : ProductionVifWire.AsciiLaw)
    (vifLen : ProductionVifWire.ExactSizeLen)
    (splitLabel : ProductionRecordLabels.SplitLabelLaw)
    (optionLabel : ProductionRecordLabels.OptionLabelLaw)
    (block : UserDataBlock) (state : DataRecords)
    (selected : selection block = ok (some state)) (inside : state.offset.val < state.data.val.length)
    (ordinary : state.data.val[state.offset.val].val % 16 ≠ 15) :
    readFirst block ⦃ result => ∃ entry, result = some entry ∧ DecodedStep state entry ⦄ :=
  read_first block state selected _ (next_decoded split empty firstByte copied splitFirst
    optionTry branch count difLen scan ascii vifLen splitLabel optionLabel state inside ordinary)

#print axioms next_decoded
#print axioms read_first_decoded

end ProductionOrdinaryRecord
