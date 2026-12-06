import WiredAflFinishProof
import WiredAflFixedSemanticProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_core ProductionFixedResponse

namespace ProductionWiredAflFixed

abbrev Application := ProductionAuthentication.Application

def fixedValues (ci a b c d status i j k l m n o p : U8) :
    Except Fault (Nat × Int × Int) := do
  let id ← decimal (ordered ci a b c d)
  let first ← countValue (ordered ci i j k l) status
  let second ← countValue (ordered ci m n o p) status
  pure (id, first, second)

def agrees (ci : U8) (input : Slice U8) (tail : List U8) (out : Application) : Prop :=
  match tail with
  | [a,b,c,d,_,status,_,_,i,j,k,l,m,n,o,p] =>
    match fixedValues ci a b c d status i j k l m n o p with
    | .ok _ => out = .Err ProductionAflFinish.Failure
    | .error (digits, accumulator) =>
      ∃ acc, acc.val = accumulator ∧ out = .Err (.IdentificationNumberError digits acc)
  | _ =>
    if tail.length < 16 then out = .Err .InsufficientData
    else out = .Err (.InvalidDataLength 17#usize input.len)

def finish (outer : Slice U8) (entry : Application) : Application :=
  match entry with
  | .Ok block => ProductionAflFinish.attach outer block
  | .Err error => .Err error

private theorem fixed_decoded (outer input : Slice U8) (strict : Bool)
    (ci a b c d access status u0 u1 i j k l m n o p : U8)
    (supported : Supported ci)
    (wire : input.val = [ci,a,b,c,d,access,status,u0,u1,i,j,k,l,m,n,o,p]) :
    (do let nested ← UserDataBlock.parse input strict; ok (finish outer nested))
      ⦃ agrees ci input [a,b,c,d,access,status,u0,u1,i,j,k,l,m,n,o,p] ⦄ := by
  apply spec_bind (exact_fields input strict ci a b c d access status u0 u1 i j k l m n o p supported wire)
  intro entry fields
  change represents _ (fixedValues ci a b c d status i j k l m n o p) entry at fields
  simp only [agrees, spec_ok]
  cases values : fixedValues ci a b c d status i j k l m n o p with
  | ok numbers =>
    cases entry with
    | Err error => simp [values, represents] at fields
    | Ok block =>
      simp [values, represents] at fields
      obtain ⟨id, first, second, rfl, _⟩ := fields
      simp [finish, ProductionAflFinish.attach]
  | error pair =>
    obtain ⟨digits, accumulator⟩ := pair
    cases entry with
    | Ok block => simp [values, represents] at fields
    | Err error =>
      cases error <;> simp [values, represents] at fields
      rename_i actual acc
      obtain ⟨rfl, value⟩ := fields
      exact ⟨acc, value, by simp [finish]⟩

theorem fixed_total (outer input : Slice U8) (strict : Bool) (ci : U8)
    (tail : List U8) (supported : Supported ci) (wire : input.val = ci :: tail) :
    (do let nested ← UserDataBlock.parse input strict; ok (finish outer nested))
      ⦃ agrees ci input tail ⦄ := by
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨access, _ | ⟨status, _ | ⟨u0, _ | ⟨u1,
    _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, _ | ⟨m, _ | ⟨n, _ | ⟨o, _ | ⟨p, _ | ⟨q, extra⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact fixed_decoded outer input strict ci a b c d access status u0 u1 i j k l m n o p supported wire
    | have small : input.val.length < 17 := by simp only [wire, List.length_cons, List.length_nil]; omega
      rw [truncated input strict ci _ supported wire small]
      simp [agrees, finish, spec_ok]
    | have large : 17 < input.val.length := by simp only [wire, List.length_cons]; omega
      rw [oversized input strict ci _ supported wire large]
      simp only [agrees, finish, bind_ok, spec_ok, List.length_cons]
      split
      · omega
      · trivial

theorem evaluated {α : Type} {computation : Result α} {post : α → Prop}
    (returns : computation ⦃ post ⦄) : ∃ value, computation = ok value ∧ post value := by
  cases result : computation <;> simp_all

theorem returns (input : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : Supported ci) (bytes : input.val = ci :: tail) :
    ∃ result, UserDataBlock.parse input strict = ok result := by
  have total := fixed_total input input strict ci tail supported bytes
  cases run : UserDataBlock.parse input strict <;> simp_all

end ProductionWiredAflFixed
