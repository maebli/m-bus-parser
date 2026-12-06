import WiredRootEllIi

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open extended_link_layer ProductionApplicationEntry

namespace ProductionWiredNestedEll

abbrev Application := core.result.Result UserDataBlock ApplicationLayerError

def ci (third : Bool) : U8 := if third then 0x8E#u8 else 0x8C#u8

def information (third : Bool) : ControlInformation := if third then .ExtendedLinkLayerIII else .ExtendedLinkLayerI

def format (third : Bool) : EllFormat := if third then .FormatIII else .FormatI

def finish (ell : ExtendedLinkLayer) (strict : Bool) (decoded : Application) : Application :=
  match decoded with
  | .Ok block =>
    match block with
    | .ApplicationMessage _ | .VariableDataStructureWithLongTplHeader .. |
      .VariableDataStructureWithShortTplHeader .. | .VariableDataStructureWithoutTplHeader .. =>
      .Ok (ProductionEllIiInner.attach ell block)
    | _ => .Err .MissingControlInformation
  | .Err (.InvalidPayload field) =>
    if strict && (field.val == (toStr "AFL message length").val) then decoded else .Err .MissingControlInformation
  | .Err _ => .Err .MissingControlInformation

noncomputable def step (body : Slice U8) (third strict : Bool) : Result Application := do
  match ExtendedLinkProof.expected (format third) (body.val.drop 1) with
  | .Err error => ok (.Err error)
  | .Ok (ell, _) =>
    let inner ← UserDataBlock.parse (body.drop (if third then 11#usize else 3#usize)) strict
    ok (finish ell strict inner)

private theorem header_width (third : Bool) (bytes : List U8) (ell : ExtendedLinkLayer) (width : Usize)
    (decoded : ExtendedLinkProof.expected (format third) bytes = .Ok (ell, width)) :
    width = (if third then 10#usize else 2#usize) := by
  cases third <;> simp only [format, Bool.false_eq_true, ↓reduceIte, ExtendedLinkProof.expected] at decoded ⊢
  all_goals split at decoded <;> cases decoded <;> first | rfl | contradiction

private theorem offset_exact (width offset : Usize) (sum : 1 + width.val = offset.val) :
    (1#usize + width : Result Usize) = ok offset := by
  have fits : 1 + width.val ≤ Usize.max := by rw [sum]; scalar_tac
  have checked := Usize.add_spec (x := 1#usize) (y := width) fits
  generalize evaluated : (1#usize + width : Result Usize) = result
  rw [evaluated] at checked
  cases result using Result.cases <;> simp_all
  exact UScalar.eq_of_val_eq (by simpa using checked)

private theorem exact_step (body : Slice U8) (third strict : Bool) (tail : List U8)
    (wire : body.val = ci third :: tail) :
    UserDataBlock.proof_dispatch_nested_ell body (information third) strict = step body third strict := by
  have hasCi : (1#usize).val ≤ body.length := by simp [wire]
  unfold UserDataBlock.proof_dispatch_nested_ell step
  cases third <;> simp only [information, Bool.false_eq_true, ↓reduceIte, bind_ok]
  all_goals
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, ite_eq_left hasCi, bind_ok,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ExtendedLinkProof.parse_exact]
    have dropped : (body.drop 1#usize).val = body.val.drop 1 := by simp [Slice.drop]
    rw [dropped]
  case false =>
    simp only [format, Bool.false_eq_true, ↓reduceIte]
    cases decoded : ExtendedLinkProof.expected .FormatI (body.val.drop 1) with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok fields =>
      obtain ⟨ell, width⟩ := fields
      have size := header_width false _ _ _ decoded
      have bound := ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
      simp only [Bool.false_eq_true, ↓reduceIte] at size
      subst width
      have enough : 3 ≤ body.val.length := by simp at bound; omega
      simp [offset_exact 2#usize 3#usize (by decide), enough]
      congr 1
      funext result
      cases result with
      | Ok block => cases block <;> rfl
      | Err e => cases e <;> first | rfl | (cases strict <;> simp [finish, Str.Insts.CoreCmpPartialEqStr.eq]; split <;> rfl)
  case true =>
    simp only [format, ↓reduceIte]
    cases decoded : ExtendedLinkProof.expected .FormatIII (body.val.drop 1) with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok fields =>
      obtain ⟨ell, width⟩ := fields
      have size := header_width true _ _ _ decoded
      have bound := ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
      simp only [↓reduceIte] at size
      subst width
      have enough : 11 ≤ body.val.length := by simp at bound; omega
      simp [offset_exact 10#usize 11#usize (by decide), enough]
      congr 1
      funext result
      cases result with
      | Ok block => cases block <;> rfl
      | Err e => cases e <;> first | rfl | (cases strict <;> simp [finish, Str.Insts.CoreCmpPartialEqStr.eq]; split <;> rfl)

theorem dispatch (body : Slice U8) (third strict : Bool) (tail : List U8) (bytes : body.val = ci third :: tail) :
    ProductionApplicationEntry.outcome body strict = step body third strict := by
  have inner := exact_step body third strict tail bytes
  cases third
  · have selected : controlOutcome body 0x8C#u8 = ok (.Ok .ExtendedLinkLayerI) := rfl
    simpa [ProductionApplicationEntry.outcome, bytes, ci, information, selected, route] using inner
  · have selected : controlOutcome body 0x8E#u8 = ok (.Ok .ExtendedLinkLayerIII) := rfl
    simpa [ProductionApplicationEntry.outcome, bytes, ci, information, selected, route] using inner

def innerBody (body : Slice U8) (third : Bool) : Slice U8 :=
  body.drop (if third then 11#usize else 3#usize)

def isWrapper (bytes : List U8) : Prop :=
  bytes.head? = some (ci false) ∨ bytes.head? = some (ci true)

inductive Trace (strict : Bool) : Slice U8 → Application → Prop where
  | leaf {body outcome} (ordinary : ¬ isWrapper body.val)
      (decoded : ProductionApplicationEntry.outcome body strict = ok outcome) :
      Trace strict body outcome
  | badHeader {body third tail error} (wire : body.val = ci third :: tail)
      (decoded : ExtendedLinkProof.expected (format third) (body.val.drop 1) = .Err error) :
      Trace strict body (.Err error)
  | wrapper {body third tail ell width inner} (wire : body.val = ci third :: tail)
      (decoded : ExtendedLinkProof.expected (format third) (body.val.drop 1) = .Ok (ell, width))
      (rest : Trace strict (innerBody body third) inner) :
      Trace strict body (finish ell strict inner)

theorem trace_exact (strict : Bool) {body : Slice U8} {outcome : Application}
    (trace : Trace strict body outcome) :
    ProductionApplicationEntry.outcome body strict = ok outcome := by
  induction trace with
  | leaf _ decoded => exact decoded
  | badHeader wire decoded =>
    rw [dispatch _ _ _ _ wire, step, decoded]
  | wrapper wire decoded rest ih =>
    rw [dispatch _ _ _ _ wire, step, decoded]
    change (do let inner ← UserDataBlock.parse (innerBody _ _) strict; ok (finish _ strict inner)) = _
    rw [ProductionPublicDispatch.exact, ih]
    exact bind_ok _ _

theorem trace_exists
    (leaf : ∀ body : Slice U8, ¬ isWrapper body.val →
      ∃ outcome, ProductionApplicationEntry.outcome body strict = ok outcome)
    (body : Slice U8) : ∃ outcome, Trace strict body outcome := by
  induction height : body.val.length using Nat.strong_induction_on generalizing body with
  | ind n ih =>
    by_cases wrapped : isWrapper body.val
    · have descend (third : Bool) (head : body.val.head? = some (ci third)) :
          ∃ outcome, Trace strict body outcome := by
        obtain ⟨tail, wire⟩ := List.head?_eq_some_iff.mp head
        cases checked : ExtendedLinkProof.expected (format third) (body.val.drop 1) with
        | Err error => exact ⟨.Err error, .badHeader wire checked⟩
        | Ok header =>
          obtain ⟨ell, width⟩ := header
          have shorter : (innerBody body third).val.length < n := by
            rw [← height]
            cases third <;> simp [innerBody, Slice.drop, wire]
          obtain ⟨outcome, traced⟩ := ih _ shorter _ rfl
          exact ⟨_, .wrapper wire checked traced⟩
      exact wrapped.elim (descend false) (descend true)
    · obtain ⟨outcome, returned⟩ := leaf body wrapped
      exact ⟨outcome, .leaf wrapped returned⟩

def retainedEll : UserDataBlock → Option ExtendedLinkLayer
  | .ExtendedLinkLayerOnly ell => some ell
  | .ApplicationMessage msg => msg.extended_link_layer
  | .VariableDataStructureWithLongTplHeader ell .. |
    .VariableDataStructureWithShortTplHeader ell .. |
    .VariableDataStructureWithoutTplHeader ell .. => ell
  | _ => none

def retainedLongHeader : UserDataBlock → Option LongTplHeader
  | .VariableDataStructureWithLongTplHeader _ _ header _ => some header
  | .ApplicationMessage msg =>
    match msg.transport_header with
    | .Long header => some header
    | _ => none
  | _ => none

theorem attach_keeps_long_header (ell : ExtendedLinkLayer) (value : UserDataBlock) :
    retainedLongHeader (ProductionEllIiInner.attach ell value) = retainedLongHeader value := by
  cases value <;> rfl

theorem finish_keeps_outer (ell : ExtendedLinkLayer) (strict : Bool) (inner value : UserDataBlock)
    (passed : finish ell strict (.Ok inner) = .Ok value) :
    retainedEll value = some ell ∧ retainedLongHeader value = retainedLongHeader inner := by
  cases inner <;> simp [finish] at passed
  all_goals subst value; exact ⟨rfl, by rfl⟩

#print axioms trace_exact
#print axioms trace_exists
#print axioms finish_keeps_outer

end ProductionWiredNestedEll
