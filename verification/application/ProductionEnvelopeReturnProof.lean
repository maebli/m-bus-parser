import ProductionNestedEllDispatchProof
import WiredAflNestedProof
import ProductionCiRecognitionProof
import WiredTransportStatusProof
import WiredRootRecordSelection

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open extended_link_layer ProductionApplicationEntry

namespace ProductionWiredEnvelopeReturn

def Returns {α : Type} (run : Result α) : Prop := ∃ value, run = ok value

def Leaf (byte : U8) : Prop :=
  byte ≠ 0x8C#u8 ∧ byte ≠ 0x8D#u8 ∧ byte ≠ 0x8E#u8 ∧ byte ≠ 0x90#u8

def LeafReturns : Prop := ∀ (body : Slice U8) (strict : Bool) (byte : U8) (tail : List U8),
  body.val = byte :: tail → Leaf byte → Returns (UserDataBlock.parse body strict)

private theorem from_spec {α : Type} {run : Result α} {property : α → Prop}
    (checked : run ⦃ property ⦄) : Returns run := by
  cases result : run using Result.cases <;> simp_all [Returns]

private theorem select_returns (data : Slice U8) (strict : Bool) :
    Returns (ProductionEllIiInner.selection data strict) := by
  unfold ProductionEllIiInner.selection
  cases source : data.val.head? with
  | none => exact ⟨_, rfl⟩
  | some byte =>
    simp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · cases recognized : ProductionCiRecognition.recognized byte.val with
        | false =>
          rw [ProductionCiRecognition.error_exact byte recognized, bind_ok]
          exact ⟨_, rfl⟩
        | true =>
          obtain ⟨control, accepted⟩ := (ProductionCiRecognition.recognized_iff byte).1 recognized
          rw [accepted, bind_ok]
          exact ⟨_, rfl⟩

private theorem fallback_returns (ell : ExtendedLinkLayer) (byte : U8) (payload : Slice U8) :
    Returns (ProductionEllIiInner.outerFallback ell byte payload) := by
  obtain ⟨status, ran⟩ := from_spec (OmsShortTransport.status_preserved ell.communication_control)
  simp only [ProductionEllIiInner.outerFallback, ran, bind_ok]
  obtain ⟨word, converted⟩ := from_spec (WireBytes.littleEndianWord 0#u8 0#u8)
  simp only [ConfigurationField.from_bytes, converted, bind_ok]
  exact ⟨_, rfl⟩

private theorem type_two (body : Slice U8) (strict : Bool) (tail : List U8)
    (bytes : body.val = 0x8D#u8 :: tail)
    (child : Returns (UserDataBlock.parse (body.drop 9#usize) strict)) : Returns (UserDataBlock.parse body strict) := by
  rw [ProductionEllIiInner.dispatches body strict (by simp [bytes])]
  unfold ProductionEllIiInner.outcome
  cases header : ExtendedLinkProof.expected .FormatII (body.val.drop 1) with
  | Err error => exact ⟨_, rfl⟩
  | Ok fields =>
    obtain ⟨ell, width⟩ := fields
    simp only [RootRecordSelection.ell_exact, bind_ok]
    cases encrypted : RootRecordSelection.ellEncrypted ell with
    | true => exact fallback_returns ell _ _
    | false =>
      obtain ⟨decision, selected⟩ := select_returns (body.drop 9#usize) strict
      simp only [ProductionEllIiInner.afterSecurity, Bool.false_eq_true, ↓reduceIte, selected, bind_ok]
      cases decision with
      | Err error => exact ⟨_, rfl⟩
      | Ok admit =>
        cases admit with
        | false => exact fallback_returns ell _ _
        | true =>
          obtain ⟨decoded, ran⟩ := child
          rw [ProductionPublicDispatch.exact] at ran
          rw [ran, bind_ok]
          cases decoded <;> exact ⟨_, rfl⟩

private theorem authenticated (body : Slice U8) (strict : Bool) (tail : List U8)
    (bytes : body.val = 0x90#u8 :: tail) (leaf : LeafReturns) : Returns (UserDataBlock.parse body strict) := by
  have head : body.val.head? = some 0x90#u8 := by simp [bytes]
  have run := ProductionAflNested.public_dispatch body strict head
  have route : UserDataBlock.parse body strict = ProductionAflNested.outcome body strict := by cases strict <;> exact run
  rw [route]
  unfold ProductionAflNested.outcome
  cases header : ProductionAflNested.header body strict with
  | Err e => exact ⟨_, rfl⟩
  | Ok fields =>
    have accepted := ProductionAflNested.accepted_header body strict fields header
    obtain ⟨byte, first, allowed⟩ := AflHeaderProof.accepted_transport_control _ _ accepted
    rcases source : fields.transport with _ | ⟨ci, rest⟩
    · simp [source] at first
    · have same : ci = byte := by simpa [source] using first
      subst ci
      have ordinary : Leaf byte := by
        repeat' constructor
        all_goals rintro rfl; exact allowed (by decide)
      have inner := (ProductionAflNested.accepted_transport_bytes body strict fields header).trans source
      obtain ⟨decoded, returned⟩ := leaf _ strict byte rest inner ordinary
      rw [ProductionAflNested.inner_exact _ strict byte (by simp [inner]) ordinary.2.2.2] at returned
      simp only [returned, bind_ok]
      cases decoded <;> exact ⟨_, rfl⟩

private theorem type_one_or_three (body : Slice U8) (strict third : Bool) (tail : List U8)
    (bytes : body.val = ProductionWiredNestedEll.ci third :: tail)
    (child : Returns (UserDataBlock.parse (body.drop (if third then 11#usize else 3#usize)) strict)) :
    Returns (UserDataBlock.parse body strict) := by
  rw [ProductionPublicDispatch.exact, ProductionWiredNestedEll.dispatch body third strict tail bytes]
  unfold ProductionWiredNestedEll.step
  cases header : ExtendedLinkProof.expected (ProductionWiredNestedEll.format third) (body.val.drop 1) with
  | Err e => exact ⟨_, rfl⟩
  | Ok fields =>
    obtain ⟨ell, width⟩ := fields
    obtain ⟨value, returned⟩ := child
    simp only [returned, bind_ok]
    exact ⟨_, rfl⟩

theorem all_application_inputs (leaf : LeafReturns) (body : Slice U8) (strict : Bool) :
    Returns (UserDataBlock.parse body strict) := by
  induction height : body.val.length using Nat.strong_induction_on generalizing body with
  | ind n ih =>
    rcases bytes : body.val with _ | ⟨byte, tail⟩
    · rw [ProductionPublicDispatch.exact]
      exact ⟨.Err .MissingControlInformation, by simp [ProductionApplicationEntry.outcome, bytes]⟩
    · have child (width : Usize) (positive : 0 < width.val) : Returns (UserDataBlock.parse (body.drop width) strict) := by
        apply ih _ _ _ rfl
        rw [← height]
        simp [bytes, Slice.drop]
        omega
      by_cases one : byte = 0x8C#u8
      · subst byte
        exact type_one_or_three body strict false tail bytes (child 3#usize (by decide))
      by_cases two : byte = 0x8D#u8
      · subst byte
        exact type_two body strict tail bytes (child 9#usize (by decide))
      by_cases three : byte = 0x8E#u8
      · subst byte
        exact type_one_or_three body strict true tail bytes (child 11#usize (by decide))
      by_cases afl : byte = 0x90#u8
      · subst byte
        exact authenticated body strict tail bytes leaf
      exact leaf body strict byte tail bytes ⟨one,two,three,afl⟩

end ProductionWiredEnvelopeReturn
