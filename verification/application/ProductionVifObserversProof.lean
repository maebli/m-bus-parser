import OrthogonalOnObservers

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information

namespace ProductionVifObservers

private theorem split_exact (bytes : Slice α) :
    core.slice.Slice.split_first bytes = ok (bytes.val.head?.map fun first => (first, bytes.drop 1#usize)) := by
  have first : core.slice.Slice.first bytes = ok bytes.val.head? := rfl
  unfold core.slice.Slice.split_first
  rw [first]
  cases wire : bytes.val with
  | nil =>
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, wire, Slice.length]
  | cons first tail =>
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, wire]

def extensions (decode : U8 → Bool → List α) : List U8 → Bool → List α
  | [], _ => []
  | byte :: tail, flagged =>
    if byte = 252#u8 then extensions decode tail true
    else decode byte flagged ++ (if !flagged && byte.val % 128 == 127 then [] else extensions decode tail false)

abbrev RowLaw (project : VifInfo → Slice α) (decode : U8 → Bool → List α) : Prop :=
  ∀ byte flag, orthogonal_vife_info byte flag ⦃ row => (project row).val = decode byte flag ⦄

private def remaining (decode : U8 → Bool → List α) (state : OrthogonalVifes) : List α :=
  extensions decode state.vife.val state.combinable_ext

private def OrthogonalStep (project : VifInfo → Slice α) (decode : U8 → Bool → List α)
    (before : List α) (size : Nat) (result : Option VifInfo × OrthogonalVifes) : Prop :=
  match result.1 with
  | none => before = [] ∧ remaining decode result.2 = []
  | some row => before = (project row).val ++ remaining decode result.2 ∧ result.2.vife.val.length < size

private theorem orthogonal_exact (project : VifInfo → Slice α) (decode : U8 → Bool → List α)
    (law : RowLaw project decode) (bytes : Slice U8) (flagged : Bool) :
    proof_orthogonal_next bytes flagged ⦃ OrthogonalStep project decode (extensions decode bytes.val flagged) bytes.val.length ⦄ := by
  generalize size : bytes.val.length = n
  induction n using Nat.strong_induction_on generalizing bytes flagged with
  | ind n ih =>
    rw [proof_orthogonal_next.eq_def]
    simp only [split_exact, bind_ok]
    cases wire : bytes.val with
    | nil => simp [wire, spec_ok, OrthogonalStep, remaining, extensions]
    | cons byte tail =>
      have dropped : (bytes.drop 1#usize).val = tail := by simp [wire]
      have shorter : (bytes.drop 1#usize).val.length < n := by simp_all; omega
      simp only [List.head?_cons, Option.map_some]
      by_cases prefixByte : byte = 252#u8
      · simp only [prefixByte, ite_true, extensions]
        apply spec_mono (ih _ shorter (bytes.drop 1#usize) true rfl)
        rintro ⟨item, rest⟩ exactRow
        cases item <;> simp_all [OrthogonalStep]
        omega
      · simp [prefixByte]
        have mask : byte &&& 127#u8 = 127#u8 ↔ byte.val % 128 = 127 := by
          rw [UScalar.eq_equiv]
          change byte.val &&& (2^7-1) = 127 ↔ _
          rw [Nat.and_two_pow_sub_one_eq_mod]
        cases flagged <;> simp only [Bool.false_eq_true, ite_false, ite_true, lift, bind_ok]
        · by_cases stop : byte.val % 128 = 127
          · simp only [mask.mpr stop, ite_true, bind_ok]
            apply spec_bind (law byte false)
            intro row exactRow
            simp [spec_ok, OrthogonalStep, extensions, prefixByte, stop, remaining, Std.Array.empty,
              Array.val_to_slice, exactRow, wire] at *
            omega
          · simp only [mt mask.mp stop, ite_false, bind_ok]
            apply spec_bind (law byte false)
            intro row exactRow
            simp_all [spec_ok, OrthogonalStep, extensions, remaining]
        · apply spec_bind (law byte true)
          intro row exactRow
          simp_all [spec_ok, OrthogonalStep, extensions, remaining]

def Pull (before : List α) (item : Option α) (after : List α) : Prop :=
  item = before.head? ∧ after = before.tail

private abbrev ObserverState (α : Type) := Slice α × OrthogonalVifes
private abbrev ObserverResult (α : Type) := Option α × Slice α × OrthogonalVifes

private def loopBody (project : VifInfo → Slice α) (state : ObserverState α) :
    Result (ControlFlow (ObserverState α) (ObserverResult α)) := do
  let entry ← core.slice.Slice.split_first state.1
  match entry with
  | none =>
    let (row, rest) ← OrthogonalVifes.Insts.CoreIterTraitsIteratorIteratorVifInfo.next state.2
    let branch ← core.option.Option.Insts.CoreOpsTry_traitTry.branch row
    match branch with
    | .Continue info => ok (.cont (project info, rest))
    | .Break residual =>
      let item ← core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual α residual
      ok (.done (item, state.1, rest))
  | some pair =>
    let (first, tail) := pair
    ok (.done (some first, tail, state.2))

private theorem loop_exact (project : VifInfo → Slice α) (decode : U8 → Bool → List α)
    (law : RowLaw project decode) (initial : ObserverState α) :
    loop (loopBody project) initial ⦃ fun (item, current, rest) =>
      Pull (initial.1.val ++ remaining decode initial.2) item (current.val ++ remaining decode rest) ⦄ := by
  apply loop.spec_decr_nat (fun (_, rest) => rest.vife.val.length)
    (fun (current, rest) => current.val ++ remaining decode rest = initial.1.val ++ remaining decode initial.2)
  · rintro ⟨current, rest⟩ invariant
    dsimp only at invariant ⊢
    simp only [loopBody, split_exact, bind_ok]
    cases wire : current.val with
    | cons value tail =>
      simp only [List.head?_cons, Option.map_some]
      rw [← invariant]
      simp [Pull, wire]
    | nil =>
      simp only [List.head?_nil, Option.map_none]
      apply spec_bind (orthogonal_exact project decode law rest.vife rest.combinable_ext)
      rintro ⟨row, next⟩ checked
      cases row with
      | none =>
        rcases checked with ⟨empty, nextEmpty⟩
        change remaining decode rest = [] at empty
        rw [← invariant]
        simp [Pull, wire, empty, nextEmpty,
          core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          core.intrinsics.assume, TrustedRustStdModel.assume, TrustedRustStdModel.option_never_discriminant_zero, spec_ok]
      | some row =>
        rcases checked with ⟨ordered, decreased⟩
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, spec_ok]
        refine ⟨?_, decreased⟩
        rw [← invariant, wire, List.nil_append]
        exact ordered.symm
  · rfl

def labelValues (decode : U8 → Bool → List ValueLabel) (state : ValueLabels) : List ValueLabel :=
  state.current.val ++ remaining decode state.rest

theorem label_next (decode : U8 → Bool → List ValueLabel) (law : RowLaw VifInfo.labels decode) (state : ValueLabels) :
    ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next state ⦃ result => Pull (labelValues decode state) result.1 (labelValues decode result.2) ⦄ := by
  have same : (fun (current, rest) => ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body current rest) =
      loopBody VifInfo.labels := by
    funext pair
    cases pair
    simp only [loopBody, ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body]
    congr 1
    funext entry
    cases entry <;> rfl
  unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop
  rw [same]
  apply spec_bind (loop_exact VifInfo.labels decode law (state.current, state.rest))
  rintro ⟨item, current, rest⟩ returned
  exact (spec_ok _).mpr returned

theorem label_start (decode : U8 → Bool → List ValueLabel) (value : ValueInformation) :
    value.labels ⦃ state => labelValues decode state =
      value.head_labels.val ++ extensions decode value.orthogonal.val false ⦄ := by
  simp [labelValues, remaining, ValueInformation.labels,
    ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone, spec_ok]

#print axioms label_next
#print axioms label_start

def unitValues (decode : U8 → Bool → List value_information.Unit) (state : Units) : List value_information.Unit :=
  state.current.val ++ remaining decode state.rest

theorem unit_next (decode : U8 → Bool → List value_information.Unit) (law : RowLaw VifInfo.units decode) (state : Units) :
    Units.Insts.CoreIterTraitsIteratorIteratorUnit.next state ⦃ result => Pull (unitValues decode state) result.1 (unitValues decode result.2) ⦄ := by
  have same : (fun (current, rest) => Units.Insts.CoreIterTraitsIteratorIteratorUnit.next_loop.body current rest) =
      loopBody VifInfo.units := by
    funext pair
    cases pair
    simp only [loopBody, Units.Insts.CoreIterTraitsIteratorIteratorUnit.next_loop.body]
    congr 1
    funext entry
    cases entry <;> rfl
  unfold Units.Insts.CoreIterTraitsIteratorIteratorUnit.next Units.Insts.CoreIterTraitsIteratorIteratorUnit.next_loop
  rw [same]
  apply spec_bind (loop_exact VifInfo.units decode law (state.current, state.rest))
  rintro ⟨item, current, rest⟩ returned
  exact (spec_ok _).mpr returned

theorem unit_start (decode : U8 → Bool → List value_information.Unit) (value : ValueInformation) :
    value.units ⦃ state => unitValues decode state =
      value.head_units.val ++ extensions decode value.orthogonal.val false ⦄ := by
  simp [unitValues, remaining, ValueInformation.units,
    ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone, spec_ok]

#print axioms unit_next
#print axioms unit_start

def takeNext (next : σ → Result (Option α × σ)) : Nat → σ → Result (List α × σ)
  | 0, state => ok ([], state)
  | count + 1, state => do
    let (item, rest) ← next state
    match item with
    | none => ok ([], rest)
    | some value =>
      let (values, final) ← takeNext next count rest
      ok (value :: values, final)

theorem take_exact (next : σ → Result (Option α × σ)) (view : σ → List α)
    (pull : ∀ state, next state ⦃ result => Pull (view state) result.1 (view result.2) ⦄)
    (count : Nat) (state : σ) :
    takeNext next count state ⦃ result =>
      result.1 = (view state).take count ∧ view result.2 = (view state).drop count ⦄ := by
  induction count generalizing state with
  | zero => simp [takeNext, spec_ok]
  | succ count ih =>
    unfold takeNext
    apply spec_bind (pull state)
    rintro ⟨item, rest⟩ ⟨head, tail⟩
    dsimp only at head tail ⊢
    cases observed : view state with
    | nil => simp_all [spec_ok]
    | cons value values =>
      subst item
      rw [observed] at tail ⊢
      apply spec_bind (ih rest)
      rintro ⟨taken, final⟩ ⟨takenExact, finalExact⟩
      change taken = List.take count (view rest) at takenExact
      simp [spec_ok, takenExact, finalExact, tail]

theorem collect_exact (next : σ → Result (Option α × σ)) (view : σ → List α)
    (pull : ∀ state, next state ⦃ result => Pull (view state) result.1 (view result.2) ⦄)
    (state : σ) :
    takeNext next (view state).length state ⦃ result =>
      result.1 = view state ∧ view result.2 = [] ⦄ :=
  spec_mono (take_exact next view pull (view state).length state) (by
    intro result exact
    simpa using exact)

def collectNext (next : σ → Result (Option α × σ)) (state : σ) : Result (List α × σ) :=
  loop (fun (reversed, before) => do
    let (item, after) ← next before
    match item with
    | none => ok (.done (reversed.reverse, after))
    | some value => ok (.cont (value :: reversed, after))) ([], state)

theorem collect_until_none (next : σ → Result (Option α × σ)) (view : σ → List α)
    (pull : ∀ state, next state ⦃ result => Pull (view state) result.1 (view result.2) ⦄)
    (state : σ) :
    collectNext next state ⦃ result => result.1 = view state ∧ view result.2 = [] ⦄ := by
  unfold collectNext
  apply loop.spec_decr_nat (fun (_, current) => (view current).length)
    (fun (reversed, current) => reversed.reverse ++ view current = view state)
  · rintro ⟨reversed, current⟩ invariant
    apply spec_bind (pull current)
    rintro ⟨item, after⟩ ⟨head, tail⟩
    change item = (view current).head? at head
    change view after = (view current).tail at tail
    subst item
    cases observed : view current with
    | nil => simp_all [spec_ok]
    | cons value values => simp_all [spec_ok, List.reverse_cons, List.append_assoc]
  · simp

theorem labels_taken (decode : U8 → Bool → List ValueLabel) (law : RowLaw VifInfo.labels decode)
    (value : ValueInformation) (count : Nat) :
    (do
      let start ← value.labels
      takeNext ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next count start) ⦃ result =>
        let expected := value.head_labels.val ++ extensions decode value.orthogonal.val false
        result.1 = expected.take count ∧ labelValues decode result.2 = expected.drop count ⦄ := by
  apply spec_bind (label_start decode value)
  intro state matched
  rw [← matched]
  exact take_exact _ _ (label_next decode law) _ _

theorem units_taken (decode : U8 → Bool → List value_information.Unit) (law : RowLaw VifInfo.units decode)
    (value : ValueInformation) (count : Nat) :
    (do
      let start ← value.units
      takeNext Units.Insts.CoreIterTraitsIteratorIteratorUnit.next count start) ⦃ result =>
        let expected := value.head_units.val ++ extensions decode value.orthogonal.val false
        result.1 = expected.take count ∧ unitValues decode result.2 = expected.drop count ⦄ := by
  apply spec_bind (unit_start decode value)
  intro state matched
  rw [← matched]
  exact take_exact _ _ (unit_next decode law) _ _

theorem labels_collected (decode : U8 → Bool → List ValueLabel) (law : RowLaw VifInfo.labels decode)
    (value : ValueInformation) :
    (do
      let start ← value.labels
      collectNext ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next start) ⦃ result =>
        result.1 = value.head_labels.val ++ extensions decode value.orthogonal.val false ∧
        labelValues decode result.2 = [] ⦄ := by
  apply spec_bind (label_start decode value)
  intro state matched
  rw [← matched]
  exact collect_until_none _ _ (label_next decode law) _

theorem units_collected (decode : U8 → Bool → List value_information.Unit) (law : RowLaw VifInfo.units decode)
    (value : ValueInformation) :
    (do
      let start ← value.units
      collectNext Units.Insts.CoreIterTraitsIteratorIteratorUnit.next start) ⦃ result =>
        result.1 = value.head_units.val ++ extensions decode value.orthogonal.val false ∧
        unitValues decode result.2 = [] ⦄ := by
  apply spec_bind (unit_start decode value)
  intro state matched
  rw [← matched]
  exact collect_until_none _ _ (unit_next decode law) _

open ProductionOrthogonalVife

theorem labels_exact (value : ValueInformation) :
    (do
      let start ← value.labels
      collectNext ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next start) ⦃ result =>
        result.1 = value.head_labels.val ++ extensions predictedLabels value.orthogonal.val false ∧
        labelValues predictedLabels result.2 = [] ⦄ := by
  apply labels_collected
  intro byte flag
  apply spec_mono (ProductionOrthogonalVife.exact byte flag)
  exact fun _ row => row.1

theorem units_exact (value : ValueInformation) :
    (do
      let start ← value.units
      collectNext Units.Insts.CoreIterTraitsIteratorIteratorUnit.next start) ⦃ result =>
        result.1 = value.head_units.val ++ extensions predictedUnits value.orthogonal.val false ∧
        unitValues predictedUnits result.2 = [] ⦄ := by
  apply units_collected
  intro byte flag
  apply spec_mono (ProductionOrthogonalVife.exact byte flag)
  exact fun _ row => row.2

#print axioms labels_exact
#print axioms units_exact
#print axioms collect_exact
#print axioms collect_until_none
#print axioms labels_taken
#print axioms units_taken
#print axioms labels_collected
#print axioms units_collected

end ProductionVifObservers
