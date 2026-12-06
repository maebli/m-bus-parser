import ProductionWiredNestedEllProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot ProductionWiredNestedEll

namespace ProductionWiredNestedRouting

def layout (byte : U8) : Option Bool :=
  if byte = 0x8C#u8 then some false else if byte = 0x8E#u8 then some true else none

private theorem selected_ci (byte : U8) (third : Bool) (selected : layout byte = some third) :
    byte = ci third := by
  unfold layout at selected
  split at selected
  · cases selected
    assumption
  · split at selected
    · cases selected
      assumption
    · contradiction

private def offset (third : Bool) : Usize := if third then 11#usize else 3#usize

private theorem smaller (body : Slice U8) (byte : U8) (tail : List U8) (third : Bool)
    (source : body.val = byte :: tail) : (body.drop (offset third)).val.length < body.val.length := by
  cases third <;> simp [offset, source]

noncomputable def decoded (body : Slice U8) (strict : Bool) : Result ProductionWiredRoot.Application :=
  match _source : body.val with
  | [] => ProductionApplicationEntry.outcome body strict
  | byte :: tail =>
    match layout byte with
    | none => ProductionApplicationEntry.outcome body strict
    | some third =>
      match ExtendedLinkProof.expected (format third) tail with
      | .Err error => ok (.Err error)
      | .Ok (ell, _) => do
        let child ← decoded (body.drop (offset third)) strict
        ok (finish ell strict child)
termination_by body.val.length
decreasing_by exact smaller body byte tail third _source

theorem application_exact (body : Slice U8) (strict : Bool) :
    UserDataBlock.parse body strict = decoded body strict := by
  induction height : body.val.length using Nat.strong_induction_on generalizing body with
  | ind n ih =>
    rw [decoded]
    rcases source : body.val with _ | ⟨byte, tail⟩
    · simpa using ProductionPublicDispatch.exact body strict
    · cases selected : layout byte with
      | none => simpa [selected] using ProductionPublicDispatch.exact body strict
      | some third =>
        have code := selected_ci byte third selected
        subst byte
        have head : body.val.head? = some (ci third) := by simp [source]
        have actual : UserDataBlock.parse body strict = step body third strict := by
          rw [ProductionPublicDispatch.exact]
          have extracted := ProductionWiredNestedEll.dispatch body third strict tail source
          exact extracted
        rw [actual]
        simp only [selected, step, source, List.drop_succ_cons, List.drop_zero]
        cases header : ExtendedLinkProof.expected (format third) tail with
        | Err error => rfl
        | Ok fields =>
          obtain ⟨ell, width⟩ := fields
          have size := smaller body (ci third) tail third source
          rw [height] at size
          have child := ih _ size (body.drop (offset third)) rfl
          unfold offset at child ⊢
          rw [child]

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address bytes) :
    ∃ frame body, ProductionWired.carries control function address bytes (.Ok frame) ∧
      payload frame = some body ∧ body.val = bytes ∧
      parse strict wire = (do let result ← decoded body strict; ok (ProductionWiredPayload.packetResult strict frame result)) := by
  obtain ⟨frame, body, fields, hasBody, source, ran⟩ := ProductionWiredPayload.payload_from_wire wire strict control function address bytes link
  refine ⟨frame, body, fields, hasBody, source, ?_⟩
  rwa [← ProductionPublicDispatch.exact, application_exact] at ran

#print axioms application_exact
#print axioms from_wire

end ProductionWiredNestedRouting
