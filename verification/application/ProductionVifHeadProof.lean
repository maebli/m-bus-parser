import ProductionVifWithTransformsProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionVifMetadataPath ProductionVifeTransforms

noncomputable section
namespace ProductionVifHead

abbrev HeadResult := core.result.Result VifInfo DataInformationError

def HeadSafe : HeadResult → Prop
  | .Ok row => jumpFits row.scale.val ∧ jumpFits row.offset.val
  | .Err _ => True

def TableHeadSafe : HeadResult → Prop
  | .Ok row => jumpFits row.scale.val ∧ jumpFits row.offset.val
  | .Err _ => False

private theorem cast_byte (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac)

private theorem and3 (byte : U8) : (byte &&& 3#u8).val = byte.val % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 2

private theorem and7 (byte : U8) : (byte &&& 7#u8).val = byte.val % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 3

private theorem and15 (byte : U8) : (byte &&& 15#u8).val = byte.val % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 4

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private abbrev maskedOption (second : Option U8) : Result (Option U8) := by
  first
  | exact core.option.Option.map
      proof_main_head_3.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8 second ()
  | exact core.option.Option.map
      nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8 second ()

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem masked_second (second : Option U8) :
    maskedOption second = ok (second.map (fun byte => byte &&& 127#u8)) := by
  first
  | cases second <;> simp [maskedOption, core.option.Option.map,
      proof_main_head_3.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8.call_once]
  | cases second <;> simp [maskedOption, core.option.Option.map,
      nested_main_vife_info.closure.Insts.CoreOpsFunctionFnOnceTupleU8U8.call_once]

local macro "finish_row" : tactic =>
  `(tactic| (
    try simp only [spec_ok, HeadSafe, TableHeadSafe, jumpFits, cast_byte, and3, and7, and15] at *
    all_goals first
      | solve | simp
      | scalar_tac))

local macro "table_rows" : tactic =>
  `(tactic| (
    repeat' first
      | (solve
          | apply spec_bind (ProductionSensorTable.oms_nested_bounded _)
            intro _ checked
            obtain ⟨⟨low, high⟩, offset⟩ := checked
            simp only [spec_ok, TableHeadSafe, jumpFits, offset]
            omega)
      | simp only [lift, bind_ok, Std.bind_assoc, bind_assoc_eq, VifInfo.EMPTY, masked_second,
          Option.map_some, Option.map_none]
      | split
      | unfold nested_main_vife_info
    all_goals first
      | finish_row
      | (step; all_goals finish_row)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem primary_head (field : ValueInformationField) : proof_primary_vif field ⦃ HeadSafe ⦄ := by
  unfold proof_primary_vif
  simp only [lift, bind_ok]
  split
  · unfold proof_primary_integral
    table_rows
  · split
    · unfold proof_primary_running_time
      table_rows
    · split
      · unfold proof_primary_power
        table_rows
      · split
        · unfold proof_primary_flow
          table_rows
        · split
          · rename_i beyondFlow _
            have inTemperature : 88#u8 ≤ field.data &&& 127#u8 := by scalar_tac
            simp only [proof_primary_temperature, lift, bind_ok, inTemperature, ite_true]
            table_rows
          · unfold proof_primary_parameters
            table_rows

set_option maxHeartbeats 0 in
theorem alternate_table (first : Option U8) : proof_alternate_head first ⦃ TableHeadSafe ⦄ := by
  cases first with
  | none => simp [proof_alternate_head, VifInfo.EMPTY, TableHeadSafe, jumpFits]
  | some first =>
    simp only [proof_alternate_head, lift, bind_ok]
    split
    · unfold proof_alternate_head_0
      table_rows
    · split
      · unfold proof_alternate_head_1
        table_rows
      · split
        · unfold proof_alternate_head_2
          table_rows
        · unfold proof_alternate_head_3
          table_rows

set_option maxHeartbeats 0 in
theorem main_table (first second : Option U8) : proof_main_head first second ⦃ TableHeadSafe ⦄ := by
  cases first with
  | none => simp [proof_main_head, VifInfo.EMPTY, TableHeadSafe, jumpFits]
  | some first =>
    simp only [proof_main_head, lift, bind_ok]
    split
    · unfold proof_main_head_0
      table_rows
    · split
      · unfold proof_main_head_1
        table_rows
      · split
        · unfold proof_main_head_2
          table_rows
        · cases second <;> (unfold proof_main_head_3; table_rows)

theorem alternate_head (first : Option U8) : proof_alternate_head first ⦃ HeadSafe ⦄ :=
  spec_mono (alternate_table first) (by intro row checked; cases row <;> simp_all [HeadSafe, TableHeadSafe])

theorem main_head (first second : Option U8) : proof_main_head first second ⦃ HeadSafe ⦄ :=
  spec_mono (main_table first second) (by intro row checked; cases row <;> simp_all [HeadSafe, TableHeadSafe])

theorem head_exact_return (field : ValueInformationField) (first second : Option U8) :
    head_vif_info field first second ⦃ HeadSafe ⦄ := by
  obtain ⟨byte⟩ := field
  simp only [head_vif_info, coding_exact, bind_ok]
  cases classified : codingOf byte.val with
  | Primary => exact primary_head ⟨byte⟩
  | MainVIFExtension => simpa [proof_nonprimary_vif, coding_exact, classified] using main_head first second
  | AlternateVIFExtension => simpa [proof_nonprimary_vif, coding_exact, classified] using alternate_head first
  | _ => simp [proof_nonprimary_vif, coding_exact, classified, HeadSafe, jumpFits, lift, VifInfo.EMPTY]

theorem head_returns : HeadReturns := by
  intro field first second
  have checked := head_exact_return field first second
  cases outcome : head_vif_info field first second with
  | ret result => exact ⟨result, rfl⟩
  | vis effect continuation => simp [outcome] at checked
  | div => simp [outcome] at checked

theorem head_bounds : HeadBounds := by
  intro field first second head returned
  have checked := head_exact_return field first second
  simpa [returned, HeadSafe] using checked

theorem metadata_with_head
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (block : ValueInformationBlock)
    (bounded : ∀ ext, block.value_information_extension = some ext → ext.val.length ≤ 10) :
    ∃ result, convert block = ok result :=
  bounded_metadata_returns firstByte copied splitFirst optionTry branch head_returns head_bounds block bounded

#print axioms primary_head
#print axioms alternate_table
#print axioms main_table
#print axioms alternate_head
#print axioms main_head
#print axioms head_exact_return
#print axioms head_returns
#print axioms head_bounds
#print axioms metadata_with_head

end ProductionVifHead
