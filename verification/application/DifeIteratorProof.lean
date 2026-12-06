import DifeIterator

open Aeneas Aeneas.Std Result WP m_bus_application_layer.data_information

noncomputable section
namespace DifeIteratorProof

private abbrev next :=
  DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.next

private abbrev nextBack :=
  DataInformationFieldExtensions.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorDataInformationFieldExtension.next_back

private abbrev sizeHint :=
  DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.size_hint

noncomputable def splitFirst : Slice U8 → Result (Option (U8 × Slice U8)) :=
  m_bus_application_layer.core.slice.Slice.split_first

noncomputable def splitLast : Slice U8 → Result (Option (U8 × Slice U8)) :=
  m_bus_application_layer.core.slice.Slice.split_last

def firstAgrees (bytes : List U8) : Option (U8 × Slice U8) → Prop
  | none => bytes = []
  | some (head, tail) => bytes = head :: tail.val

def lastAgrees (bytes : List U8) : Option (U8 × Slice U8) → Prop
  | none => bytes = []
  | some (last, front) => bytes = front.val ++ [last]

def ResidualLaw : Prop :=
  m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    DataInformationFieldExtension none = ok none

theorem next_exact (data : Slice U8) (split : splitFirst data ⦃ firstAgrees data.val ⦄)
    (residual : ResidualLaw) :
    next data ⦃ fun (byte, suffix) =>
      byte.map (·.data) = data.val.head? ∧ suffix.val = data.val.drop 1 ⦄ := by
  unfold next DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.next
  apply spec_bind split
  rintro (_ | ⟨head, tail⟩) wire
  all_goals
    simp only [m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    try rw [show _ = ok none from residual]
    simp [firstAgrees] at wire
    simp [spec_ok, wire]

theorem next_back_exact (data : Slice U8) (split : splitLast data ⦃ lastAgrees data.val ⦄)
    (residual : ResidualLaw) :
    nextBack data ⦃ fun (byte, front) =>
      byte.map (·.data) = data.val.getLast? ∧ front.val = data.val.dropLast ⦄ := by
  unfold nextBack DataInformationFieldExtensions.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorDataInformationFieldExtension.next_back
  apply spec_bind split
  rintro (_ | ⟨last, front⟩) wire
  all_goals
    simp only [m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    try rw [show _ = ok none from residual]
    simp [lastAgrees] at wire
    simp [spec_ok, wire]

theorem size_hint_exact (data : Slice U8) :
    sizeHint data ⦃ fun (low, high) =>
      low.val = data.val.length ∧ high.map UScalar.val = some data.val.length ⦄ := by
  simp [sizeHint, DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.size_hint,
    Slice.len, spec_ok]

noncomputable def take (count : Nat) (data : Slice U8) : Result (List U8 × Slice U8) :=
  match count with
  | 0 => ok ([], data)
  | count + 1 => do
    let (byte, suffix) ← next data
    match byte with
    | none => ok ([], suffix)
    | some head =>
      let (rest, final) ← take count suffix
      ok (head.data :: rest, final)

theorem take_exact (count : Nat) (data : Slice U8)
    (split : ∀ input : Slice U8, splitFirst input ⦃ firstAgrees input.val ⦄) (residual : ResidualLaw) :
    take count data ⦃ fun (front, suffix) =>
      front = data.val.take count ∧ suffix.val = data.val.drop count ⦄ := by
  induction count generalizing data with
  | zero => simp [take, spec_ok]
  | succ count ih =>
    unfold take
    apply spec_bind (next_exact data (split data) residual)
    rintro ⟨byte, suffix⟩ ⟨head, tail⟩
    cases wire : data.val with
    | nil =>
      have none : byte = none := by simpa [wire] using head
      subst byte
      simp [spec_ok, wire, tail]
    | cons first rest =>
      cases byte with
      | none => simp [wire] at head
      | some byte =>
        have initial : byte.data = first := by simpa [wire] using head
        have remaining : suffix.val = rest := by simpa [wire] using tail
        apply spec_bind (ih suffix)
        rintro ⟨read, final⟩ ⟨rfl, finalBytes⟩
        simp [spec_ok, initial, remaining, finalBytes]

#print axioms next_exact
#print axioms next_back_exact
#print axioms size_hint_exact
#print axioms take_exact

end DifeIteratorProof
