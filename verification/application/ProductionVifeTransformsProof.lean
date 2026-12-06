import VifeCatalog

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer.value_information

noncomputable section
namespace ProductionVifeTransforms

def SliceSplit : Prop :=
  ∀ bytes : Slice U8, m_bus_application_layer.core.slice.Slice.split_first bytes =
    ok (bytes.val.head?.map fun byte => (byte, bytes.drop 1#usize))

def marker : Nat → Bool → List U8 → Bool
  | 0, _, _ | _, _, [] => false
  | n + 1, combinable, byte :: tail =>
    if byte = 252#u8 then marker n true tail
    else if combinable then marker n false tail
    else
      match byte &&& 127#u8 with
      | 61#uscalar => true
      | 127#uscalar => false
      | _ => marker n false tail

private theorem returns_with {α : Type} {act : Result α} {post : α → Prop}
    (checked : act ⦃ post ⦄) : ∃ value, act = ok value ∧ post value := by
  cases act with
  | ret value => exact ⟨value, rfl, (spec_ok value).mp checked⟩
  | vis effect continuation => simp at checked
  | div => simp at checked

private theorem fuel_positive (fuel : Usize) (n : Nat) (count : fuel.val = n + 1) :
    fuel ≠ 0#usize := by
  intro eq
  subst fuel
  change 0 = n + 1 at count
  omega

private theorem decrement (fuel : Usize) (n : Nat) (count : fuel.val = n + 1) :
    ∃ previous : Usize, fuel - 1#usize = ok previous ∧ previous.val = n := by
  have one : (1#usize).val = 1 := rfl
  obtain ⟨previous, returned, width, _⟩ :=
    returns_with (UScalar.sub_spec (x := fuel) (y := 1#usize) (by omega))
  exact ⟨previous, returned, by omega⟩

theorem marker_exact (splitFirst : SliceSplit) (fuel : Usize) (bytes : Slice U8) (combinable : Bool) :
    proof_nonmetric_marker bytes combinable fuel = ok (marker fuel.val combinable bytes.val) := by
  generalize counted : fuel.val = count
  induction count generalizing fuel bytes combinable with
  | zero =>
    have zero : fuel = 0#usize := by scalar_tac
    simp [proof_nonmetric_marker.eq_def, zero, marker]
  | succ n ih =>
    obtain ⟨previous, reduced, previousCount⟩ := decrement fuel n counted
    have positive := fuel_positive fuel n counted
    rw [proof_nonmetric_marker.eq_def]
    simp only [positive, ite_false, splitFirst bytes, bind_ok]
    cases wire : bytes.val with
    | nil => rfl
    | cons byte tail =>
      have suffix : (bytes.drop 1#usize).val = tail := by simp [wire]
      simp only [List.head?_cons, Option.map_some, marker]
      by_cases prefixByte : byte = 252#u8
      · simp [prefixByte, reduced, ih previous _ true previousCount, suffix]
      · cases combinable
        · simp only [prefixByte, ite_false, Bool.false_eq_true, lift, bind_ok]
          simp [reduced, ih previous _ false previousCount, suffix, prefixByte]
          generalize byte &&& 127#u8 = masked
          split <;> simp_all
        · simp [prefixByte, reduced, ih previous _ false previousCount, suffix]

abbrev RowLookup := U8 → Bool → VifInfo

def foldSpec (row : RowLookup) : Nat → Bool → List U8 → Int × Int → Int × Int
  | 0, _, _, current | _, _, [], current => current
  | n + 1, combinable, byte :: tail, (scale, offset) =>
    if byte = 252#u8 then foldSpec row n true tail (scale, offset)
    else
      let info := row byte combinable
      let updated := (scale + info.scale.val, offset + info.offset.val)
      if !combinable && (byte &&& 127#u8) = 127#u8 then updated
      else foldSpec row n false tail updated

def inBudget (fuel : Nat) (value : Int) : Prop :=
  -11000 + 1000 * fuel ≤ value ∧ value ≤ 11000 - 1000 * fuel

def jumpFits (delta : Int) : Prop := -1000 ≤ delta ∧ delta ≤ 1000

def RowLaw (row : RowLookup) : Prop :=
  ∀ byte combinable,
    orthogonal_vife_info byte combinable = ok (row byte combinable) ∧
    jumpFits (row byte combinable).scale.val ∧ jumpFits (row byte combinable).offset.val

private theorem next_budget (n : Nat) (current delta : Int)
    (value : inBudget (n + 1) current) (adjustment : jumpFits delta) :
    inBudget n (current + delta) := by
  unfold inBudget jumpFits at *
  omega

private theorem scalar_budget (n : Nat) (value : Int) (bound : inBudget n value) :
    IScalar.min .Isize ≤ value ∧ value ≤ IScalar.max .Isize := by
  have low : IScalar.min .Isize ≤ -11000 := by scalar_tac
  have high : 11000 ≤ IScalar.max .Isize := by scalar_tac
  unfold inBudget at bound
  omega

set_option linter.unusedSimpArgs false in
theorem fold_exact (splitFirst : SliceSplit) (row : RowLookup) (rows : RowLaw row)
    (fuel : Usize) (bytes : Slice U8) (combinable : Bool) (scale offset : Isize)
    (scaleBound : inBudget fuel.val scale.val) (offsetBound : inBudget fuel.val offset.val) :
    proof_vife_fold bytes combinable (scale, offset) fuel ⦃ result =>
      (result.1.val, result.2.val) = foldSpec row fuel.val combinable bytes.val (scale.val, offset.val) ⦄ := by
  generalize counted : fuel.val = count at *
  induction count generalizing fuel bytes combinable scale offset with
  | zero =>
    have zero : fuel = 0#usize := by scalar_tac
    simp [proof_vife_fold.eq_def, zero, foldSpec, spec_ok]
  | succ n ih =>
    have positive := fuel_positive fuel n counted
    obtain ⟨previous, reduced, previousCount⟩ := decrement fuel n counted
    rw [proof_vife_fold.eq_def]
    simp only [positive, ite_false, splitFirst bytes, bind_ok]
    cases wire : bytes.val with
    | nil => simp [foldSpec, spec_ok]
    | cons byte tail =>
      have suffix : (bytes.drop 1#usize).val = tail := by simp [wire]
      simp only [List.head?_cons, Option.map_some, bind_ok, foldSpec]
      by_cases prefixByte : byte = 252#u8
      · have nextScale := next_budget n scale.val 0 scaleBound (by norm_num [jumpFits])
        have nextOffset := next_budget n offset.val 0 offsetBound (by norm_num [jumpFits])
        simp only [Int.add_zero] at nextScale nextOffset
        simpa [prefixByte, reduced, suffix] using
          ih previous (bytes.drop 1#usize) true scale offset previousCount nextScale nextOffset
      · obtain ⟨lookup, scaleJump, offsetJump⟩ := rows byte combinable
        have nextScale := next_budget n scale.val (row byte combinable).scale.val scaleBound scaleJump
        have nextOffset := next_budget n offset.val (row byte combinable).offset.val offsetBound offsetJump
        have scaleFits := scalar_budget n _ nextScale
        have offsetFits := scalar_budget n _ nextOffset
        change (if byte = 252#u8 then (do
          let i ← fuel - 1#usize
          proof_vife_fold (bytes.drop 1#usize) true (scale, offset) i)
        else (do
          let info ← orthogonal_vife_info byte combinable
          let updatedScale ← scale + info.scale
          let updatedOffset ← offset + info.offset
          if combinable then
            let i ← fuel - 1#usize
            proof_vife_fold (bytes.drop 1#usize) false (updatedScale, updatedOffset) i
          else
            let masked ← lift (byte &&& 127#u8)
            if masked = 127#u8 then ok (updatedScale, updatedOffset)
            else
              let i ← fuel - 1#usize
              proof_vife_fold (bytes.drop 1#usize) false (updatedScale, updatedOffset) i)) ⦃ _ ⦄
        simp only [prefixByte, ite_false, lookup, bind_ok]
        refine spec_bind (IScalar.add_spec scaleFits.1 scaleFits.2) ?_
        intro scale' scaleSum
        refine spec_bind (IScalar.add_spec offsetFits.1 offsetFits.2) ?_
        intro offset' offsetSum
        have scaleSafe : inBudget n scale'.val := by simpa only [scaleSum] using nextScale
        have offsetSafe : inBudget n offset'.val := by simpa only [offsetSum] using nextOffset
        have recursive := ih previous (bytes.drop 1#usize) false scale' offset'
          previousCount scaleSafe offsetSafe
        cases combinable
        · by_cases stop : (byte &&& 127#u8) = 127#u8
          · simp [stop, scaleSum, offsetSum, spec_ok, lift]
          · simpa [stop, scaleSum, offsetSum, lift, reduced, suffix] using recursive
        · simpa [scaleSum, offsetSum, reduced, suffix] using recursive

theorem nonmetric_exact (splitFirst : SliceSplit)
    (coding : ValueInformationCoding) (vif : U8) (first : Option U8)
    (chain : ValueInformationFieldExtensions)
    (candidate : Option (Slice m_bus_application_layer.value_information.Unit × Isize))
    (selected : proof_nonmetric_candidates coding vif first = ok candidate) :
    non_metric_units coding vif first chain =
      ok (if marker chain.val.length false chain.val then candidate else none) := by
  cases candidate with
  | none => simp [non_metric_units, selected]
  | some pair =>
    simp [non_metric_units, selected, marker_exact splitFirst, Slice.len]
    split <;> rfl

theorem bounded_fold (splitFirst : SliceSplit) (row : RowLookup) (rows : RowLaw row)
    (bytes : Slice U8) (bounded : bytes.val.length ≤ 10)
    (scale offset : Isize) (headScale : jumpFits scale.val) (headOffset : jumpFits offset.val) :
    proof_vife_fold bytes false (scale, offset) (Slice.len bytes) ⦃ result =>
      (result.1.val, result.2.val) = foldSpec row bytes.val.length false bytes.val (scale.val, offset.val) ⦄ := by
  change bytes.length ≤ 10 at bounded
  have scaleBound : inBudget (Slice.len bytes).val scale.val := by
    unfold inBudget jumpFits at *
    rw [Slice.len_val]
    omega
  have offsetBound : inBudget (Slice.len bytes).val offset.val := by
    unfold inBudget jumpFits at *
    rw [Slice.len_val]
    omega
  simpa only [Slice.len_val] using
    fold_exact splitFirst row rows (Slice.len bytes) bytes false scale offset scaleBound offsetBound

theorem fold_spec_budget (row : RowLookup) (rows : RowLaw row) (fuel : Nat) (combinable : Bool)
    (bytes : List U8) (scale offset : Int)
    (scaleBound : inBudget fuel scale) (offsetBound : inBudget fuel offset) :
    inBudget 0 (foldSpec row fuel combinable bytes (scale, offset)).1 ∧
      inBudget 0 (foldSpec row fuel combinable bytes (scale, offset)).2 := by
  induction fuel generalizing combinable bytes scale offset with
  | zero =>
    exact ⟨scaleBound, offsetBound⟩
  | succ fuel ih =>
    cases bytes with
    | nil =>
      simp only [foldSpec]
      unfold inBudget at *
      constructor <;> omega
    | cons byte tail =>
      rw [foldSpec]
      split
      · have nextScale := next_budget fuel scale 0 scaleBound (by norm_num [jumpFits])
        have nextOffset := next_budget fuel offset 0 offsetBound (by norm_num [jumpFits])
        exact ih true tail scale offset (by simpa using nextScale) (by simpa using nextOffset)
      · obtain ⟨_, validScale, validOffset⟩ := rows byte combinable
        have nextScale := next_budget fuel scale _ scaleBound validScale
        have nextOffset := next_budget fuel offset _ offsetBound validOffset
        split
        · dsimp only
          unfold inBudget at *
          constructor <;> omega
        · exact ih false tail _ _ nextScale nextOffset

#print axioms fold_spec_budget

#print axioms nonmetric_exact
#print axioms bounded_fold

#print axioms fold_exact

#print axioms marker_exact

end ProductionVifeTransforms
