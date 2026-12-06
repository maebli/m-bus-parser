import RecordLabelsOnWiredRecords
import HeaderStdOnFormatMessage
import TrustedSizeOnWiredRecords

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.value_information ProductionRecordLabels
set_option linter.unusedSimpArgs false

namespace ProductionInverseLabel

def isInverse : ValueLabel → Bool
  | .InverseCompactProfile => true
  | _ => false

def scan : Bool → List U8 → Bool
  | _, [] => false
  | flag, byte :: tail =>
    if byte = 252#u8 then scan true tail
    else if !flag && decide (byte.val % 128 = 127) then false
    else (!flag && decide (byte.val % 128 = 19)) || scan false tail

private theorem masked127 (byte : U8) : (byte &&& 127#u8).val = byte.val % 128 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 7

private theorem byte_literal (n : Nat) : (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := by
  simp [UScalar.val]

private theorem masked7 (byte : U8) : (byte &&& 7#u8).val = byte.val % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 3

private theorem masked3 (byte : U8) : (byte &&& 3#u8).val = byte.val % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 2

private theorem cast_byte (byte : U8) : (UScalar.hcast .Isize byte).val = byte.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .Isize byte (by scalar_tac)

local macro "row_labels" : tactic =>
  `(tactic| (
    try simp only [lift, bind_ok, VifInfo.EMPTY]
    repeat' split
    all_goals
      try step
    all_goals
      try simp only [cast_byte, masked7, masked3] at *
      try scalar_tac
    all_goals
      try simp only [spec_ok, Slice.from_val, Array.to_slice, Array.make, Array.empty, isInverse,
        List.any_nil, List.any_cons, Bool.false_or, Bool.true_or, Bool.or_false,
        Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and]
      try simp only [UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv, masked127, byte_literal] at *
      try simp [byte_literal, UScalar.ofNatCore_val_eq, isInverse, Std.Array.empty, Array.to_slice] at *
      all_goals first | rfl | omega))

set_option maxHeartbeats 0 in
private theorem row (byte : U8) (flag : Bool) :
    orthogonal_vife_info byte flag ⦃ info =>
      info.labels.val.any isInverse = (!flag && decide (byte.val % 128 = 19)) ⦄ := by
  cases flag
  · simp only [orthogonal_vife_info, Bool.false_eq_true, ite_false, lift, bind_ok]
    split
    · unfold proof_orthogonal_row_0
      row_labels
    · split
      · unfold proof_orthogonal_row_1
        row_labels
      · split
        · unfold proof_orthogonal_row_2
          row_labels
        · unfold proof_orthogonal_row_3
          row_labels
  · unfold orthogonal_vife_info
    simp only [Bool.true_eq, ite_true]
    unfold proof_combinable_row
    row_labels

set_option maxHeartbeats 2000000 in
private theorem orthogonal (bytes : Slice U8) (flag : Bool) :
    proof_orthogonal_next bytes flag ⦃ result =>
      scan flag bytes.val = match result.1 with
        | none => false
        | some info => info.labels.val.any isInverse || scan result.2.combinable_ext result.2.vife.val ⦄ := by
  generalize size : bytes.val.length = n
  induction n using Nat.strong_induction_on generalizing bytes flag with
  | ind n ih =>
    rw [proof_orthogonal_next.eq_def]
    simp only [ProductionHeaderStd.split_exact bytes, bind_ok]
    cases wire : bytes.val with
    | nil => simp [spec_ok, wire, scan]
    | cons byte tail =>
      have rest : (bytes.drop 1#usize).val = tail := by simp [wire]
      have short : (bytes.drop 1#usize).val.length < n := by rw [rest]; simp [wire] at size; omega
      simp only [wire, List.head?_cons, Option.map_some, scan]
      let remainder := bytes.drop 1#usize
      change (if byte = 252#u8 then proof_orthogonal_next remainder true else do
        let next ← if flag then ok remainder else do
          let mask ← lift (byte &&& 127#u8)
          if mask = 127#u8 then ok (Array.to_slice (Std.Array.empty U8)) else ok remainder
        let info ← orthogonal_vife_info byte flag
        ok (some info, ⟨next, false⟩)) ⦃ _ ⦄
      by_cases isPrefix : byte = 252#u8
      · simpa [isPrefix, rest] using ih _ short (bytes.drop 1#usize) true rfl
      · simp only [isPrefix, ite_false]
        have masked : (byte &&& 127#u8).val = byte.val % 128 := by
          simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 7
        cases flag
        · have stops : (byte &&& 127#u8) = 127#u8 ↔ byte.val % 128 = 127 := by
            rw [UScalar.eq_equiv, masked]
            rfl
          simp only [Bool.false_eq_true, ite_false, lift, bind_ok, stops, Bool.not_false, Bool.true_and]
          by_cases stop : byte.val % 128 = 127
          · simp only [stop, ite_true, bind_ok]
            apply spec_bind (row byte false)
            intro info labels
            rw [spec_ok]
            have notInverse : byte.val % 128 ≠ 19 := by omega
            simpa [labels, notInverse, Array.to_slice] using (show scan false (Std.Array.empty U8).val = false from rfl)
          · simp only [stop, ite_false, bind_ok]
            apply spec_bind (row byte false)
            intro info labels
            rw [spec_ok]
            simp [labels, remainder, rest]
        · simp only [ite_true, Bool.not_true, Bool.false_and, ite_false, Bool.false_or, bind_ok]
          apply spec_bind (row byte true)
          intro info labels
          rw [spec_ok]
          simp [labels, remainder, rest]

private def hasInverse (state : ValueLabels) : Bool :=
  state.current.val.any isInverse || scan state.rest.combinable_ext state.rest.vife.val

private theorem label (state : ValueLabels) :
    labelNext state ⦃ result =>
      hasInverse state = match result.1 with
        | none => false
        | some item => isInverse item || hasInverse result.2 ⦄ := by
  unfold labelNext
  apply spec_bind (Pₘ := fun (item, labels, rest) =>
    hasInverse state = match item with | none => false | some item => isInverse item || hasInverse ⟨labels, rest⟩)
  · unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop
    apply loop.spec_decr_nat (fun (labels, rest) => rest.vife.val.length)
      (fun (labels, rest) => hasInverse ⟨labels, rest⟩ = hasInverse state)
    · rintro ⟨labels, rest⟩ invariant
      dsimp only
      unfold ValueLabels.Insts.CoreIterTraitsIteratorIteratorValueLabel.next_loop.body
      simp only [ProductionHeaderStd.split_exact labels, bind_ok]
      cases wire : labels.val with
      | nil =>
        simp only [List.head?_nil, Option.map_none]
        have options : OptionLabelLaw := by
          constructor
          · intro item
            cases item <;> rfl
          · exact TrustedProductionFieldSize.option_residual_correct _ none
        apply spec_bind
          (spec_and (orthogonal rest.vife rest.combinable_ext)
            (orthogonal_returns ProductionHeaderStd.split_exact rest.vife rest.combinable_ext))
        rintro ⟨item, next⟩ ⟨observed, _, decreases⟩
        simp only [options.1, bind_ok]
        cases item with
        | none =>
          simp [options.2, spec_ok]
          rw [← invariant]
          simpa [hasInverse, wire] using observed
        | some info =>
          exact (spec_ok _).mpr ⟨by simpa [hasInverse, wire, observed] using invariant, decreases rfl⟩
      | cons first tail =>
        simp only [List.head?_cons, Option.map_some]
        apply (spec_ok _).mpr
        rw [← invariant]
        simp [hasInverse, wire, Bool.or_assoc]
    · rfl
  · rintro ⟨item, labels, rest⟩ checked
    exact (spec_ok _).mpr checked

set_option linter.unusedSectionVars false in
private theorem compare_inverse (label : ValueLabel) :
    ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq label .InverseCompactProfile = ok (isInverse label) := by
  cases label <;> simp [ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq, ValueLabel.read_discriminant, isInverse]

theorem scan_exact (state : ValueLabels) : proof_label_any state .InverseCompactProfile = ok (hasInverse state) := by
  generalize bytes : state.rest.vife.val.length = n
  induction n using Nat.strong_induction_on generalizing state with
  | ind n byteIH =>
    generalize labels : state.current.val.length = m
    induction m using Nat.strong_induction_on generalizing state with
    | ind m labelIH =>
      rw [proof_label_any.eq_def]
      have options : OptionLabelLaw := by
        constructor
        · intro item
          cases item <;> rfl
        · exact TrustedProductionFieldSize.option_residual_correct _ none
      have checked := spec_and (label state) (label_returns ProductionHeaderStd.split_exact ProductionHeaderStd.split_exact options state)
      cases returned : labelNext state with
      | div => simp [returned] at checked
      | vis effect cont => simp [returned] at checked
      | ret result =>
        rw [returned, spec_ok] at checked
        obtain ⟨item, tail⟩ := result
        obtain ⟨seen, advances⟩ := checked
        unfold labelNext at returned
        rw [returned]
        simp only [bind_ok]
        cases item with
        | none => exact congrArg ok seen.symm
        | some item =>
          change (do
            let b ← ValueLabel.Insts.CoreCmpPartialEqValueLabel.eq item .InverseCompactProfile
            if b then ok true else proof_label_any tail .InverseCompactProfile) = ok (hasInverse state)
          rw [compare_inverse, bind_ok]
          by_cases found : isInverse item
          · simp [seen, found]
          · have rest : hasInverse state = hasInverse tail := by simpa [found] using seen
            simp only [found, ite_false, rest]
            rcases advances rfl with less | ⟨same, less⟩
            · exact byteIH _ (less.trans_eq bytes) tail rfl
            · exact labelIH _ (less.trans_eq labels) tail (same.trans bytes) rfl

theorem has_label_exact (arg : ValueInformation) :
    arg.has_label .InverseCompactProfile =
      ok (arg.head_labels.val.any isInverse || scan false arg.orthogonal.val) := by
  unfold ValueInformation.has_label ValueInformation.labels
  simp only [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneShared.clone, bind_ok]
  exact scan_exact _

#print axioms has_label_exact

end ProductionInverseLabel
