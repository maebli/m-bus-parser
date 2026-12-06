import ProductionVifeRowsProof
import ProductionNonmetricRowsProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information

noncomputable section
namespace ProductionVifMetadataPath

abbrev convert :=
  ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private def readoutFamily : ValueInformationCoding := by
  first | exact .AnyValueInformationField | exact .ManufacturerSpecific

def codingOf (raw : Nat) : ValueInformationCoding :=
  if raw = 0xFB then .AlternateVIFExtension else
    match raw % 128 with
    | 0x7C => .PlainText
    | 0x7D => .MainVIFExtension
    | 0x7E => readoutFamily
    | 0x7F => .ManufacturerSpecific
    | _ => .Primary

theorem coding_exact (byte : U8) :
    ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from ⟨byte⟩ =
      ok (codingOf byte.val) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

theorem main_head_dispatch (byte : U8) (first second : Option U8)
    (main : byte.val % 128 = 125) :
    head_vif_info ⟨byte⟩ first second = proof_main_head first second := by
  have route : codingOf byte.val = .MainVIFExtension := by
    have different : byte.val ≠ 251 := by omega
    simp [codingOf, different, main]
  simp [head_vif_info, proof_nonprimary_vif, coding_exact, route]

theorem alternate_head_dispatch (first second : Option U8) :
    head_vif_info ⟨251#u8⟩ first second = proof_alternate_head first := by
  simp [head_vif_info, proof_nonprimary_vif, coding_exact, codingOf]

open ProductionVifeTransforms

abbrev foldScale (orthogonal : OrthogonalVifes) (head : VifInfo) :=
  proof_vife_fold orthogonal.vife orthogonal.combinable_ext (head.scale, head.offset)
    (Slice.len orthogonal.vife)

def assemble (head : VifInfo) (units : Slice value_information.Unit)
    (chain : ValueInformationFieldExtensions) (scale offset : Isize) : ValueInformation :=
  ⟨head.labels, units, chain, scale, offset⟩

def fits (value : Int) : Prop :=
  IScalar.min .Isize ≤ value ∧ value ≤ IScalar.max .Isize

def ExtendedPost (orthogonal : OrthogonalVifes) (head : VifInfo) (scale offset : Isize)
    (units : Option (Slice value_information.Unit × Isize))
    (result : core.result.Result ValueInformation DataInformationError) : Prop :=
      match result, units with
      | .Ok decoded, none => decoded = assemble head head.units orthogonal.vife scale offset
      | .Ok decoded, some (alternate, delta) =>
        decoded.head_labels = head.labels ∧ decoded.head_units = alternate ∧
        decoded.orthogonal = orthogonal.vife ∧ decoded.decimal_offset_exponent = offset ∧
        decoded.decimal_scale_exponent.val = scale.val + delta.val
      | .Err _, _ => False

theorem extended_metadata (coding : ValueInformationCoding) (raw : U8) (first : Option U8)
    (orthogonal : OrthogonalVifes) (head : VifInfo) (scale offset : Isize)
    (units : Option (Slice value_information.Unit × Isize))
    (folded : foldScale orthogonal head = ok (scale, offset))
    (metric : non_metric_units coding raw first orthogonal.vife = ok units)
    (bounded : ∀ alternate delta, units = some (alternate, delta) → fits (scale.val + delta.val)) :
    proof_extended_metadata coding raw first orthogonal head ⦃ result =>
      ExtendedPost orthogonal head scale offset units result ⦄ := by
  simp only [proof_extended_metadata, bind_ok, folded, metric]
  cases units with
  | none => simp [ExtendedPost, assemble, spec_ok]
  | some pair =>
    obtain ⟨alternate, delta⟩ := pair
    have safe := bounded alternate delta rfl
    refine spec_bind (IScalar.add_spec safe.1 safe.2) ?_
    intro adjusted exactScale
    simp [ExtendedPost, spec_ok, exactScale]

def PrefixLaw : Prop :=
  ∀ ext : Option ValueInformationFieldExtensions,
    proof_vif_prefix ext =
      ok ((ext.getD (Array.to_slice (Std.Array.empty U8))).val.head?,
          (ext.getD (Array.to_slice (Std.Array.empty U8))).val[1]?)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def nestedConsumesSelector : Bool := by
  first
  | have _ : Type := orthogonal_chain.closure
    exact true
  | exact false

def orthogonalDrop (coding : ValueInformationCoding) (bytes : List U8) : Nat :=
  match coding with
  | .MainVIFExtension => if nestedConsumesSelector && decide (bytes.head? = some 0xFD#u8) then 2 else 1
  | _ => 1

def orthogonalBytes (coding : ValueInformationCoding) (bytes : List U8) : List U8 :=
  match coding with
  | .MainVIFExtension | .AlternateVIFExtension => bytes.drop (orthogonalDrop coding bytes)
  | .ManufacturerSpecific => []
  | _ => bytes

def OrthogonalLaw : Prop :=
  ∀ coding ext, ∃ chain, orthogonal_chain coding ext = ok chain ∧
    chain.val = orthogonalBytes coding (ext.getD (Array.to_slice (Std.Array.empty U8))).val

def SliceFirstLaw : Prop :=
  ∀ bytes : Slice U8, core.slice.Slice.first bytes = ok bytes.val.head?

def CopiedLaw : Prop :=
  ∀ byte : Option U8, core.option.OptionShared0T.copied core.marker.CopyU8 byte = ok byte

theorem prefix_exact (firstByte : SliceFirstLaw) (copied : CopiedLaw) : PrefixLaw := by
  intro ext
  cases ext with
  | none => rfl
  | some bytes =>
    simp only [proof_vif_prefix, firstByte bytes, bind_ok]
    rw [copied _]
    simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
    rw [copied _, bind_ok]

def SplitFirstLaw : Prop :=
  ∀ bytes : Slice U8, core.slice.Slice.split_first bytes = ok
    (bytes.val.head?.map fun byte => (byte, bytes.drop 1#usize))

def OptionTryLaw : Prop :=
  (∀ item : Option (U8 × Slice U8), core.option.Option.Insts.CoreOpsTry_traitTry.branch item =
    ok (match item with | some value => .Continue value | none => .Break none)) ∧
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    ValueInformationFieldExtension none = ok none

private theorem orthogonal_next (split : SplitFirstLaw) (branch : OptionTryLaw) (bytes : Slice U8) :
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

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem orthogonal_exact (split : SplitFirstLaw) (branch : OptionTryLaw) : OrthogonalLaw := by
  intro coding ext
  let bytes := ext.getD (Array.to_slice (Std.Array.empty U8))
  have init : core.option.Option.unwrap_or ext (Array.to_slice (Std.Array.empty U8)) = bytes := by
    cases ext <;> rfl
  change ∃ chain, orthogonal_chain coding ext = ok chain ∧ chain.val = orthogonalBytes coding bytes.val
  cases coding <;> simp [orthogonal_chain, lift, bind_ok, init, orthogonal_next split branch,
    orthogonalBytes, orthogonalDrop, nestedConsumesSelector]
  all_goals first
  | rfl
  | cases wire : bytes.val with
    | nil => simp [wire, core.option.Option.is_some_and]
    | cons byte tail =>
      simp [wire, core.option.Option.is_some_and,
        orthogonal_chain.closure.Insts.CoreOpsFunctionFnOnceTupleValueInformationFieldExtensionBool.call_once]
      split <;> simp_all

def HeadReturns : Prop :=
  ∀ field first second, ∃ result, head_vif_info field first second = ok result

def ExtendedReturns : Prop :=
  ∀ coding raw first second orthogonal head,
    head_vif_info ⟨raw⟩ first second = ok (.Ok head) →
    orthogonal.vife.val.length ≤ 10 →
    ∃ scale offset units,
      foldScale orthogonal head = ok (scale, offset) ∧
      non_metric_units coding raw first orthogonal.vife = ok units ∧
      (∀ alternate delta, units = some (alternate, delta) → fits (scale.val + delta.val))

private theorem returned {α : Type} {act : Result α} {post : α → Prop}
    (checked : act ⦃ post ⦄) : ∃ value, act = ok value := by
  cases act with
  | ret value => exact ⟨value, rfl⟩
  | vis effect continuation => simp at checked
  | div => simp at checked

theorem metadata_returns (peek : PrefixLaw) (orthogonal : OrthogonalLaw)
    (head : HeadReturns) (extend : ExtendedReturns) (block : ValueInformationBlock)
    (bounded : ∀ ext, block.value_information_extension = some ext → ext.val.length ≤ 10) :
    ∃ result, convert block = ok result := by
  cases block with
  | mk vif ext text =>
    let bytes := (ext.getD (Array.to_slice (Std.Array.empty U8))).val
    let first := bytes.head?
    let second := bytes[1]?
    let coding := codingOf vif.data.val
    have decode : ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from vif =
        ok coding := by cases vif; apply coding_exact
    have clone : core.option.Option.Insts.CoreCloneClone.clone
        ValueInformationFieldExtensions.Insts.CoreCloneClone ext = ok ext := by
      cases ext <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
        ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
    have firstSecond : proof_vif_prefix ext = ok (first, second) := peek ext
    have vifClone : ValueInformationField.Insts.CoreCloneClone.clone vif = ok vif := by
      cases vif
      simp [ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone, lift]
    simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
      decode, clone, bind_ok, firstSecond]
    have guard : ∃ condition, proof_missing_first coding (core.option.Option.is_some ext)
        (core.option.Option.is_none first) = ok condition := by
      cases coding <;> cases ext <;> cases first <;>
        simp [proof_missing_first, core.option.Option.is_some, core.option.Option.is_none]
    obtain ⟨condition, guard⟩ := guard
    change ∃ result, (do
      let missing ← proof_missing_first coding (core.option.Option.is_some ext) (core.option.Option.is_none first)
      if missing then ok (.Err .DataTooShort) else
        let field ← ValueInformationField.Insts.CoreCloneClone.clone vif
        let got ← head_vif_info field first second
        let flow ← core.result.Result.Insts.CoreOpsTry.branch got
        match flow with
        | .Continue info =>
          let chain ← orthogonal_chain coding ext
          let empty ← core.slice.Slice.is_empty chain
          if empty then ok (.Ok (assemble info info.units chain info.scale info.offset))
          else proof_extended_metadata coding vif.data first ⟨chain, false⟩ info
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ValueInformation (core.convert.FromSame DataInformationError) residual) = ok result
    simp only [guard, bind_ok]
    cases condition
    · simp only [bind_ok, Bool.false_eq_true, ite_false, vifClone]
      obtain ⟨headResult, readHead⟩ := head vif first second
      rw [readHead, bind_ok]
      cases headResult with
      | Err error =>
        exact ⟨.Err error, by simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]⟩
      | Ok info =>
        obtain ⟨chain, readChain, chainBytes⟩ := orthogonal coding ext
        simp only [core.result.Result.Insts.CoreOpsTry.branch, readChain, bind_ok]
        by_cases empty : chain.val = []
        · exact ⟨.Ok (assemble info info.units chain info.scale info.offset),
            by simp [core.slice.Slice.is_empty, empty]⟩
        · simp [core.slice.Slice.is_empty, empty]
          have extBound : bytes.length ≤ 10 := by
            cases decoded : ext with
            | none => simp [bytes, decoded, Array.val_to_slice, Std.Array.empty]
            | some extension => simpa [bytes, decoded] using bounded extension decoded
          have chainBound : chain.val.length ≤ 10 := by
            have wireBound : (ext.getD (Array.to_slice (Std.Array.empty U8))).val.length ≤ 10 := extBound
            rw [chainBytes]
            cases coding <;> simp only [orthogonalBytes, List.length_drop, List.length_nil] <;> omega
          obtain ⟨scale, offset, units, folded, metric, safe⟩ :=
            extend coding vif.data first second ⟨chain, false⟩ info
              (by cases vif; exact readHead) chainBound
          exact returned (extended_metadata coding vif.data first ⟨chain, false⟩ info
            scale offset units folded metric safe)
    · exact ⟨.Err .DataTooShort, by simp⟩

def HeadBounds : Prop :=
  ∀ field first second head, head_vif_info field first second = ok (.Ok head) →
    jumpFits head.scale.val ∧ jumpFits head.offset.val

private theorem returned_with {α : Type} {act : Result α} {post : α → Prop}
    (checked : act ⦃ post ⦄) : ∃ value, act = ok value ∧ post value := by
  cases act with
  | ret value => exact ⟨value, rfl, (spec_ok value).mp checked⟩
  | vis effect continuation => simp at checked
  | div => simp at checked

theorem extended_returns (splitFirst : SliceSplit) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (headBounds : HeadBounds) : ExtendedReturns := by
  intro coding raw first second orthogonal head headResult bounded
  obtain ⟨headScale, headOffset⟩ := headBounds ⟨raw⟩ first second head headResult
  obtain ⟨row, rows⟩ := ProductionVifeRows.row_law
  let bytes := orthogonal.vife
  let fuel := Slice.len bytes
  have fuelBound : fuel.val ≤ 10 := by simpa [fuel, bytes] using bounded
  have scaleBound : inBudget fuel.val head.scale.val := by
    unfold inBudget jumpFits at *
    omega
  have offsetBound : inBudget fuel.val head.offset.val := by
    unfold inBudget jumpFits at *
    omega
  obtain ⟨⟨scale, offset⟩, foldResult, exactFold⟩ := returned_with
    (fold_exact splitFirst row rows fuel bytes orthogonal.combinable_ext
      head.scale head.offset scaleBound offsetBound)
  have budget := fold_spec_budget row rows fuel.val orthogonal.combinable_ext bytes.val
    head.scale.val head.offset.val scaleBound offsetBound
  rw [← exactFold] at budget
  obtain ⟨units, unitResult, exactUnits⟩ := returned_with
    (ProductionNonmetricRows.selected_units branch splitFirst coding raw first orthogonal.vife)
  refine ⟨scale, offset, units, foldResult, unitResult, ?_⟩
  intro alternate delta selected
  subst units
  have candidate : ProductionNonmetricRows.candidates coding raw first =
      some (alternate.val.map fun unit => (unit.name, unit.exponent.val), delta.val) := by
    split at exactUnits
    · exact exactUnits.symm
    · simp [ProductionNonmetricRows.view] at exactUnits
  have deltaBound := ProductionNonmetricRows.candidate_delta coding raw first _ delta.val candidate
  have low : IScalar.min .Isize ≤ -11003 := by scalar_tac
  have high : 11003 ≤ IScalar.max .Isize := by scalar_tac
  obtain ⟨scaleSafe, _⟩ := budget
  change inBudget 0 scale.val at scaleSafe
  unfold inBudget at scaleSafe
  unfold fits
  omega

theorem bounded_metadata_returns
    (firstByte : SliceFirstLaw) (copied : CopiedLaw) (splitFirst : SplitFirstLaw)
    (optionTry : OptionTryLaw) (branch : ProductionNonmetricRows.OptionBranchLaw)
    (head : HeadReturns) (headBounds : HeadBounds) (block : ValueInformationBlock)
    (bounded : ∀ ext, block.value_information_extension = some ext → ext.val.length ≤ 10) :
    ∃ result, convert block = ok result :=
  metadata_returns (prefix_exact firstByte copied) (orthogonal_exact splitFirst optionTry) head
    (extended_returns splitFirst branch headBounds) block bounded

#print axioms extended_returns
#print axioms bounded_metadata_returns
#print axioms metadata_returns
#print axioms prefix_exact
#print axioms orthogonal_exact

#print axioms main_head_dispatch
#print axioms alternate_head_dispatch
#print axioms extended_metadata

end ProductionVifMetadataPath
