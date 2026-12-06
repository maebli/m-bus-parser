import ProductionWiredAllReturnProof
import WiredApplicationStrictCompatibilityProof
import ProductionWireControlProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core extended_link_layer
open ProductionWiredEnvelopeReturn

namespace ProductionStrictAdmission

abbrev Application := core.result.Result UserDataBlock ApplicationLayerError

def Preserves (strict compatible : Result Application) : Prop :=
  ∀ value, strict = ok (.Ok value) → compatible = ok (.Ok value)

private theorem returns (body : Slice U8) (strict : Bool) :
    ∃ result, UserDataBlock.parse body strict = ok result :=
  all_application_inputs (ProductionWiredMessageReturn.leaf_returns ProductionMessageClosure.message_returns) body strict

private theorem leaf (body : Slice U8) (ci : U8) (head : body.val.head? = some ci)
    (notEll : ¬ (140 ≤ ci.val ∧ ci.val ≤ 142)) (notAfl : ci ≠ 144#u8) :
    UserDataBlock.parse body true = UserDataBlock.parse body false := by
  rw [ProductionPublicDispatch.exact, ProductionPublicDispatch.exact]
  apply ProductionApplicationStrictCompatibility.application_agrees
  simp [ProductionApplicationStrictCompatibility.direct, head, notAfl, ProductionApplicationStrictCompatibility.isEll]
  omega

private theorem afl_preserves (body : Slice U8) (head : body.val.head? = some 0x90#u8) :
    Preserves (UserDataBlock.parse body true) (UserDataBlock.parse body false) := by
  intro value success
  have st := ProductionAflNested.public_dispatch body true head
  have co := ProductionAflNested.public_dispatch body false head
  change UserDataBlock.parse body true = _ at st
  change UserDataBlock.parse body false = _ at co
  rw [st] at success
  rw [co]
  unfold ProductionAflNested.outcome at *
  cases hdr : AflHeaderProof.expected body.val with
  | Err e => simp [ProductionAflNested.header, hdr, AflHeaderProof.requireNoMessageLength] at success
  | Ok fields =>
    cases messageLength : fields.messageLength with
    | some _ => simp [ProductionAflNested.header, hdr, AflHeaderProof.requireNoMessageLength, messageLength] at success
    | none =>
      obtain ⟨ci, first, permitted⟩ := AflHeaderProof.accepted_transport_control _ _ hdr
      have okHeader : ProductionAflNested.header body true = .Ok fields := by
        simp [ProductionAflNested.header, hdr, AflHeaderProof.requireNoMessageLength, messageLength]
      have innerHead : (ProductionAflNested.transportSlice fields.transport).val.head? = some ci := by
        rw [ProductionAflNested.accepted_transport_bytes body true fields okHeader]; exact first
      have ordinary : ci ≠ 0x90#u8 := by rintro rfl; exact permitted (by decide)
      have agrees := leaf _ ci innerHead (by omega) ordinary
      rw [ProductionAflNested.inner_exact _ true ci innerHead ordinary,
        ProductionAflNested.inner_exact _ false ci innerHead ordinary] at agrees
      simpa [ProductionAflNested.header, hdr, AflHeaderProof.requireNoMessageLength, messageLength, agrees] using success

private theorem finish_requires_success (ell : ExtendedLinkLayer) (result : Application) (value : UserDataBlock)
    (accepted : ProductionWiredNestedEll.finish ell true result = .Ok value) :
    ∃ child, result = .Ok child ∧ ProductionWiredNestedEll.finish ell false result = .Ok value := by
  cases result with
  | Ok child => exact ⟨child, rfl, accepted⟩
  | Err e =>
    cases e <;> simp [ProductionWiredNestedEll.finish] at accepted
    split at accepted <;> contradiction

private theorem ell_step (body : Slice U8) (third : Bool) (tail : List U8)
    (bytes : body.val = ProductionWiredNestedEll.ci third :: tail)
    (child : Preserves (UserDataBlock.parse (body.drop (if third then 11#usize else 3#usize)) true)
      (UserDataBlock.parse (body.drop (if third then 11#usize else 3#usize)) false)) :
    Preserves (UserDataBlock.parse body true) (UserDataBlock.parse body false) := by
  intro value accepted
  rw [ProductionPublicDispatch.exact, ProductionWiredNestedEll.dispatch body third true tail bytes] at accepted
  rw [ProductionPublicDispatch.exact, ProductionWiredNestedEll.dispatch body third false tail bytes]
  unfold ProductionWiredNestedEll.step at *
  cases header : ExtendedLinkProof.expected (ProductionWiredNestedEll.format third) (body.val.drop 1) with
  | Err _ => simp only [header, ok.injEq] at accepted
             contradiction
  | Ok pair =>
    obtain ⟨ell, width⟩ := pair
    obtain ⟨strictResult, strictRun⟩ := returns (body.drop (if third then 11#usize else 3#usize)) true
    simp only [header, strictRun, bind_ok, ok.injEq] at accepted
    obtain ⟨inner, same, finish⟩ := finish_requires_success ell strictResult value accepted
    have compatible := child inner (strictRun.trans (congrArg ok same))
    exact
      (show (do let r ← UserDataBlock.parse (body.drop (if third then 11#usize else 3#usize)) false
                ok (ProductionWiredNestedEll.finish ell false r)) = ok (.Ok value) from
        by rw [compatible, bind_ok, ← same, finish])

private theorem selection (body : Slice U8) :
    (∃ error, ProductionEllIiInner.selection body true = ok (.Err error)) ∨
    (ProductionEllIiInner.selection body true = ok (.Ok true) ∧
      ProductionEllIiInner.selection body false = ok (.Ok true)) := by
  unfold ProductionEllIiInner.selection
  cases first : body.val.head? with
  | none => exact Or.inl ⟨_, rfl⟩
  | some byte =>
    dsimp only
    split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨rfl, rfl⟩
      · rw [ProductionWireControl.control_from, bind_ok]
        cases ProductionWireControl.selected ProductionWireControl.generationFive byte.val with
        | none => exact Or.inl ⟨_, rfl⟩
        | some _ => exact Or.inr ⟨rfl, by simp [ProductionWireControl.outcome]⟩

private theorem ell_two (body : Slice U8) (head : body.val.head? = some 0x8D#u8)
    (child : Preserves (UserDataBlock.parse (body.drop 9#usize) true) (UserDataBlock.parse (body.drop 9#usize) false)) :
    Preserves (UserDataBlock.parse body true) (UserDataBlock.parse body false) := by
  intro value accepted
  rw [ProductionEllIiInner.dispatches body true head] at accepted
  rw [ProductionEllIiInner.dispatches body false head]
  unfold ProductionEllIiInner.outcome at *
  cases header : ExtendedLinkProof.expected .FormatII (body.val.drop 1) with
  | Err _ => simp only [header, ok.injEq] at accepted; contradiction
  | Ok pair =>
    obtain ⟨ell, width⟩ := pair
    simp only [header, RootRecordSelection.ell_exact, bind_ok] at accepted ⊢
    cases encrypted : RootRecordSelection.ellEncrypted ell with
    | true => simpa [ProductionEllIiInner.afterSecurity, encrypted] using accepted
    | false =>
      simp only [encrypted, ProductionEllIiInner.afterSecurity, Bool.false_eq_true, ↓reduceIte] at accepted ⊢
      rcases selection (body.drop 9#usize) with ⟨err, rejected⟩ | ⟨strictCheck, compatCheck⟩
      · simp [rejected] at accepted
      · rw [strictCheck, bind_ok] at accepted
        rw [compatCheck, bind_ok]
        obtain ⟨strictResult, readStrict⟩ := returns (body.drop 9#usize) true
        rw [← ProductionPublicDispatch.exact, readStrict, bind_ok] at accepted
        cases strictResult with
        | Err _ => simp at accepted
        | Ok inner =>
          rw [← ProductionPublicDispatch.exact, child inner readStrict, bind_ok]
          exact accepted

theorem accepted_on_every_body (body : Slice U8) :
    Preserves (UserDataBlock.parse body true) (UserDataBlock.parse body false) := by
  induction height : body.val.length using Nat.strong_induction_on generalizing body with
  | ind n ih =>
    rcases bytes : body.val with _ | ⟨ci, tail⟩
    · unfold Preserves
      rw [ProductionPublicDispatch.exact, ProductionPublicDispatch.exact]
      simp [ProductionApplicationEntry.outcome, bytes]
    · have child (width : Usize) (positive : 0 < width.val) :
          Preserves (UserDataBlock.parse (body.drop width) true) (UserDataBlock.parse (body.drop width) false) := by
        apply ih _ _ _ rfl
        rw [← height]
        simp [bytes, Slice.drop]
        omega
      by_cases one : ci = 0x8C#u8
      · subst ci; exact ell_step body false tail bytes (child 3#usize (by decide))
      by_cases two : ci = 0x8D#u8
      · subst ci; exact ell_two body (by simp [bytes]) (child 9#usize (by decide))
      by_cases three : ci = 0x8E#u8
      · subst ci; exact ell_step body true tail bytes (child 11#usize (by decide))
      by_cases afl : ci = 0x90#u8
      · subst ci; exact afl_preserves body (by simp [bytes])
      have notEll : ¬ (140 ≤ ci.val ∧ ci.val ≤ 142) := by
        have first : ci.val ≠ 140 := fun eq => one (UScalar.eq_of_val_eq eq)
        have second : ci.val ≠ 141 := fun eq => two (UScalar.eq_of_val_eq eq)
        have third : ci.val ≠ 142 := fun eq => three (UScalar.eq_of_val_eq eq)
        omega
      rw [leaf body ci (by simp [bytes]) notEll afl]
      exact fun _ already => already

#print axioms accepted_on_every_body

end ProductionStrictAdmission
