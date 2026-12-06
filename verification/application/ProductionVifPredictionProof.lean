import VifHeadOnFormat

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionVifMetadataPath ProductionVifeTransforms

namespace ProductionVifPrediction

structure View where
  labels : List ValueLabel
  units : ProductionNonmetricRows.Units
  orthogonal : List U8
  scale : Int
  offset : Int

def unitsOf (units : Slice value_information.Unit) : ProductionNonmetricRows.Units :=
  units.val.map fun unit => (unit.name, unit.exponent.val)

def observe (result : core.result.Result ValueInformation DataInformationError) :
    Except DataInformationError View :=
  match result with
  | .Ok info => .ok ⟨info.head_labels.val, unitsOf info.head_units, info.orthogonal.val,
      info.decimal_scale_exponent.val, info.decimal_offset_exponent.val⟩
  | .Err error => .error error

abbrev HeadRows := U8 → Option U8 → Option U8 → core.result.Result VifInfo DataInformationError

def HeadExact (rows : HeadRows) : Prop :=
  ∀ field first second, head_vif_info field first second = ok (rows field.data first second)

def HeadAt (rows : HeadRows) (block : ValueInformationBlock) : Prop :=
  let bytes := (block.value_information_extension.map fun ext => ext.val).getD []
  head_vif_info block.value_information bytes.head? bytes[1]? =
    ok (rows block.value_information.data bytes.head? bytes[1]?)

theorem head_at (rows : HeadRows) (exact : HeadExact rows) (block : ValueInformationBlock) :
    HeadAt rows block := exact _ _ _

def view (coding : ValueInformationCoding) (raw : U8) (first : Option U8)
    (chain : List U8) (head : VifInfo) : View :=
  let (scale, offset) := ProductionVifeRows.foldAdjustments chain.length false chain
    (head.scale.val, head.offset.val)
  let selected := if marker chain.length false chain then
    ProductionNonmetricRows.candidates coding raw first else none
  match selected with
  | none => ⟨head.labels.val, unitsOf head.units, chain, scale, offset⟩
  | some (units, delta) => ⟨head.labels.val, units, chain, scale + delta, offset⟩

def missingFirst (coding : ValueInformationCoding) (extensions missing : Bool) : Bool :=
  match coding with
  | .MainVIFExtension | .AlternateVIFExtension => extensions && missing
  | _ => false

def predict (rows : HeadRows) (block : ValueInformationBlock) : Except DataInformationError View :=
  let bytes := (block.value_information_extension.map fun ext => ext.val).getD []
  let coding := codingOf block.value_information.data.val
  if missingFirst coding block.value_information_extension.isSome bytes.head?.isNone then .error .DataTooShort
  else match rows block.value_information.data bytes.head? bytes[1]? with
    | .Err error => .error error
    | .Ok head => .ok (view coding block.value_information.data bytes.head? (orthogonalBytes coding bytes) head)

private theorem missing (coding : ValueInformationCoding) (extensions first : Bool) :
    proof_missing_first coding extensions first = ok (missingFirst coding extensions first) := by
  cases coding <;> cases extensions <;> cases first <;> simp [proof_missing_first, missingFirst]

private theorem extended_prediction (splitFirst : SliceSplit)
    (branch : ProductionNonmetricRows.OptionBranchLaw)
    (coding : ValueInformationCoding) (raw : U8) (first second : Option U8)
    (chain : Slice U8) (head : VifInfo)
    (headResult : head_vif_info ⟨raw⟩ first second = ok (.Ok head))
    (bounded : chain.val.length ≤ 10) :
    proof_extended_metadata coding raw first ⟨chain, false⟩ head
      ⦃ result => observe result = .ok (view coding raw first chain.val head) ⦄ := by
  obtain ⟨scale, offset, units, folded, metric, safe⟩ :=
    extended_returns splitFirst branch ProductionVifHead.head_bounds coding raw first second
      ⟨chain, false⟩ head headResult bounded
  obtain ⟨scaleBound, offsetBound⟩ := ProductionVifHead.head_bounds ⟨raw⟩ first second head headResult
  have exactFold := ProductionVifeRows.bounded_fold_exact splitFirst chain bounded head.scale head.offset
    scaleBound offsetBound
  change foldScale ⟨chain, false⟩ head ⦃ _ ⦄ at exactFold
  rw [folded, spec_ok] at exactFold
  have unitView := ProductionNonmetricRows.selected_units branch splitFirst coding raw first chain
  rw [metric, spec_ok] at unitView
  apply spec_mono (extended_metadata coding raw first ⟨chain, false⟩ head scale offset units folded metric safe)
  intro result predicted
  unfold view
  rw [← exactFold, ← unitView]
  cases units with
  | none =>
    cases result with
    | Err _ => contradiction
    | Ok data =>
      change data = _ at predicted
      subst data
      rfl
  | some pair =>
    obtain ⟨alternate, delta⟩ := pair
    cases result with
    | Err _ => contradiction
    | Ok data =>
      obtain ⟨labels, units, orthogonal, outOffset, outScale⟩ := predicted
      simp [observe, ProductionNonmetricRows.view, unitsOf, labels, units, orthogonal, outOffset, outScale]

theorem exact (rows : HeadRows)
    (peek : PrefixLaw) (orthogonal : OrthogonalLaw) (splitFirst : SliceSplit)
    (branch : ProductionNonmetricRows.OptionBranchLaw) (block : ValueInformationBlock)
    (head : HeadAt rows block)
    (bounded : ∀ ext, block.value_information_extension = some ext → ext.val.length ≤ 10) :
    convert block ⦃ result => observe result = predict rows block ⦄ := by
  cases block with
  | mk vif ext text =>
    let bytes := (ext.getD (Array.to_slice (Std.Array.empty U8))).val
    let first := bytes.head?
    let second := bytes[1]?
    let coding := codingOf vif.data.val
    have listEq : (ext.map fun ext => ext.val).getD [] = bytes := by
      cases ext <;> rfl
    have rawHead : head_vif_info vif first second = ok (rows vif.data first second) := by
      unfold HeadAt at head
      simpa only [listEq] using head
    have decoded : ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from vif =
        ok coding := by cases vif; apply coding_exact
    have clone : core.option.Option.Insts.CoreCloneClone.clone
        ValueInformationFieldExtensions.Insts.CoreCloneClone ext = ok ext := by
      cases ext <;> simp [core.option.Option.Insts.CoreCloneClone.clone,
        ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
    have firstSecond : proof_vif_prefix ext = ok (first, second) := peek ext
    have vifClone : ValueInformationField.Insts.CoreCloneClone.clone vif = ok vif := by
      cases vif
      simp [ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone, lift]
    have guard : proof_missing_first coding ext.isSome first.isNone =
        ok (missingFirst coding ext.isSome first.isNone) := missing _ _ _
    unfold predict
    dsimp only
    rw [listEq]
    simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
      decoded, clone, firstSecond, bind_ok]
    change (Std.bind (proof_missing_first coding ext.isSome first.isNone) _) ⦃ result => observe result =
      if missingFirst coding ext.isSome first.isNone then .error .DataTooShort
      else match rows vif.data first second with
        | .Err error => .error error
        | .Ok info => .ok (view coding vif.data first (orthogonalBytes coding bytes) info) ⦄
    rw [guard, bind_ok]
    cases condition : missingFirst coding ext.isSome first.isNone
    · simp only [Bool.false_eq_true, ite_false, bind_ok, vifClone]
      rw [rawHead, bind_ok]
      cases selected : rows vif.data first second with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, observe, spec_ok]
      | Ok info =>
        obtain ⟨chain, readChain, chainBytes⟩ := orthogonal coding ext
        simp only [core.result.Result.Insts.CoreOpsTry.branch, readChain, bind_ok]
        rw [← chainBytes]
        by_cases empty : chain.val = []
        · simp [core.slice.Slice.is_empty, empty, view, ProductionVifeRows.foldAdjustments,
            marker, observe, spec_ok]
        · have nonzero : Slice.length chain ≠ 0 := by simpa [Slice.length] using empty
          simp only [core.slice.Slice.is_empty, nonzero, decide_false, bind_ok, Bool.false_eq_true, ite_false]
          have extBound : bytes.length ≤ 10 := by
            cases value : ext with
            | none => simp [bytes, value, Array.val_to_slice, Std.Array.empty]
            | some extension => simpa [bytes, value] using bounded extension value
          have chainBound : chain.val.length ≤ 10 := by
            change (ext.getD (Array.to_slice (Std.Array.empty U8))).val.length ≤ 10 at extBound
            rw [chainBytes]
            cases coding <;> simp only [orthogonalBytes, List.length_drop, List.length_nil] <;> omega
          exact extended_prediction splitFirst branch coding vif.data first second chain info
            (by cases vif; rw [rawHead, selected]) chainBound
    · simp [spec_ok, observe]

#print axioms exact

end ProductionVifPrediction
