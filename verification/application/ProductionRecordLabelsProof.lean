import VifeRowsOnIterator

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information ProductionVifeTransforms

namespace ProductionRecordLabels

noncomputable abbrev orthogonalNext := OrthogonalVifes.Insts.CoreIterTraitsIteratorIteratorVifInfo.next
noncomputable abbrev labelNext := ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next

def SplitLabelLaw : Prop :=
  ∀ labels : Slice ValueLabel, core.slice.Slice.split_first labels = ok
    (labels.val.head?.map fun label => (label, labels.drop 1#usize))

def OptionLabelLaw : Prop :=
  (∀ item : Option VifInfo, core.option.Option.Insts.CoreOpsTry_traitTry.branch item =
    ok (match item with | some value => .Continue value | none => .Break none)) ∧
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    ValueLabel none = ok none

theorem orthogonal_returns (split : SliceSplit) (bytes : Slice U8) (flag : Bool) :
    proof_orthogonal_next bytes flag ⦃ state =>
      state.2.vife.val.length ≤ bytes.val.length ∧
      (state.1.isSome = true → state.2.vife.val.length < bytes.val.length) ⦄ := by
  generalize size : bytes.val.length = n
  induction n using Nat.strong_induction_on generalizing bytes flag with
  | ind n ih =>
    rw [proof_orthogonal_next.eq_def]
    simp only [split bytes, bind_ok]
    cases wire : bytes.val with
    | nil => simp [spec_ok, wire]
    | cons byte tail =>
      simp only [List.head?_cons, Option.map_some]
      have shorter : (bytes.drop 1#usize).val.length < bytes.val.length := by simp [wire]
      by_cases isPrefix : byte = 252#u8
      · simp only [isPrefix]
        apply spec_mono (ih (bytes.drop 1#usize).val.length (shorter.trans_eq size)
          (bytes.drop 1#usize) true rfl)
        intro state ⟨nonIncreasing, decreases⟩
        exact ⟨nonIncreasing.trans (shorter.trans_eq size).le, fun some => (decreases some).trans (shorter.trans_eq size)⟩
      · simp [isPrefix]
        have row := ProductionVifeRows.rows_exact byte flag
        cases rowResult : orthogonal_vife_info byte flag with
        | div => simp [rowResult] at row
        | vis _ _ => simp [rowResult] at row
        | ret info =>
          cases flag
          · simp [lift, bind_ok]
            split <;> simp_all <;> omega
          · simp [rowResult, spec_ok, wire] at *
            omega

def advances (before after : ValueLabels) : Prop :=
  after.rest.vife.val.length < before.rest.vife.val.length ∨
    (after.rest.vife.val.length = before.rest.vife.val.length ∧
      after.current.val.length < before.current.val.length)

theorem label_returns (split : SliceSplit) (splitLabel : SplitLabelLaw)
    (optionLaw : OptionLabelLaw) (state : ValueLabels) :
    labelNext state ⦃ result => result.1.isSome = true → advances state result.2 ⦄ := by
  unfold labelNext
  apply spec_bind (Pₘ := fun (item, labels, rest) =>
    item.isSome = true → advances state ⟨labels, rest⟩)
  · unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop
    apply loop.spec_decr_nat (fun (labels, rest) => rest.vife.val.length)
      (fun (labels, rest) => rest.vife.val.length ≤ state.rest.vife.val.length ∧
        (rest.vife.val.length = state.rest.vife.val.length → labels = state.current))
    · rintro ⟨labels, rest⟩ ⟨upper, same⟩
      dsimp only
      unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body
      simp only [splitLabel labels, bind_ok]
      cases wire : labels.val with
      | nil =>
        simp only [List.head?_nil, Option.map_none]
        apply spec_bind (orthogonal_returns split rest.vife rest.combinable_ext)
        rintro ⟨item, next⟩ ⟨_, decreases⟩
        simp only [optionLaw.1, bind_ok]
        cases item with
        | none => simp [optionLaw.2, spec_ok]
        | some info =>
          have short := decreases rfl
          exact (spec_ok _).mpr ⟨⟨(short.trans_le upper).le,
            fun equal => False.elim (Nat.ne_of_lt (short.trans_le upper) equal)⟩, short⟩
      | cons label tail =>
        simp only [List.head?_cons, Option.map_some]
        apply (spec_ok _).mpr
        intro _
        unfold advances
        by_cases equal : rest.vife.val.length = state.rest.vife.val.length
        · exact Or.inr ⟨equal, by rw [← same equal]; simp [wire]⟩
        · exact Or.inl (Nat.lt_of_le_of_ne upper equal)
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · rintro ⟨item, labels, rest⟩ checked
    exact (spec_ok _).mpr checked

theorem any_returns (split : SliceSplit) (splitLabel : SplitLabelLaw)
    (optionLaw : OptionLabelLaw) (state : ValueLabels) (label : ValueLabel) :
    proof_label_any state label ⦃ _ => True ⦄ := by
  generalize bytes : state.rest.vife.val.length = n
  induction n using Nat.strong_induction_on generalizing state label with
  | ind n byteIH =>
    generalize labels : state.current.val.length = m
    induction m using Nat.strong_induction_on generalizing state label with
    | ind m labelIH =>
      rw [proof_label_any.eq_def]
      apply spec_bind (label_returns split splitLabel optionLaw state)
      rintro ⟨item, tail⟩ shortened
      cases item with
      | none => exact (spec_ok _).mpr trivial
      | some item =>
        simp only [ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq, bind_ok]
        change (if _ then _ else _) ⦃ _ => True ⦄
        split
        · exact (spec_ok _).mpr trivial
        · rcases shortened rfl with less | ⟨same, less⟩
          · exact byteIH _ (less.trans_eq bytes) tail label rfl
          · exact labelIH _ (less.trans_eq labels) tail label (same.trans bytes) rfl

theorem has_label_returns (split : SliceSplit) (splitLabel : SplitLabelLaw)
    (optionLaw : OptionLabelLaw) (value : ValueInformation) (label : ValueLabel) :
    ∃ found, value.has_label label = ok found := by
  have labels := any_returns split splitLabel optionLaw
    ⟨value.head_labels, ⟨value.orthogonal, false⟩⟩ label
  unfold ValueInformation.has_label ValueInformation.labels
  simp only [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneShared.clone, bind_ok]
  cases returned : proof_label_any ⟨value.head_labels, ⟨value.orthogonal, false⟩⟩ label with
  | div => simp [returned] at labels
  | vis _ _ => simp [returned] at labels
  | ret result => exact ⟨result, rfl⟩

#print axioms has_label_returns

#print axioms orthogonal_returns
#print axioms label_returns

end ProductionRecordLabels
