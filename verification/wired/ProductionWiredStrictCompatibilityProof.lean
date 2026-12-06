import ProductionWiredPayloadProof
import WiredApplicationStrictCompatibilityProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot ProductionApplicationEntry

namespace ProductionWiredStrictCompatibility

export ProductionApplicationStrictCompatibility (hasNestedAfl isEll direct application_agrees)

theorem public_application_agrees (data : Slice U8) (ordinary : direct data.val = true) :
    parse_application_layer_strict_afl data = parse_application_layer data := by
  have marker : AuthMarkerLaw data := by
    unfold AuthMarkerLaw
    cases data.val.head? with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant]
    | some byte => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  exact ProductionApplicationStrictCompatibility.public_application_agrees data ordinary rfl marker

def strictResult : core.result.Result Packet MbusError → core.result.Result Packet MbusError
  | .Err error => .Err error
  | .Ok packet => require packet

theorem at_link_agreement (wire : Slice U8)
    (agrees : ∀ frame body, link wire = ok (.Ok frame) → payload frame = some body →
      parse_application_layer_strict_afl body = parse_application_layer body) :
    strict wire = (do let compatible ← legacy wire; ok (strictResult compatible)) := by
  rw [ProductionWiredRoot.strict_exact, ProductionWiredRoot.legacy_exact]
  unfold ProductionWiredRoot.outcome
  cases linked : link wire with
  | div => simp
  | vis e k =>
    have checked := ProductionWired.parse_correct ProductionWiredStd.slice_fold wire rfl rfl
    change link wire ⦃ _ ⦄ at checked
    simp [linked] at checked
  | ret result =>
    cases result with
    | Err error => simp [strictResult]
    | Ok frame =>
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      unfold assemble
      cases data : payload frame with
      | none => simp [strictResult]
      | some body =>
        have eq := agrees frame body linked data
        simp only [parserFor, ↓reduceIte, Bool.false_eq_true, eq, Std.bind_assoc, bind_ok, strictResult]

theorem at_link (wire : Slice U8)
    (ordinary : ∀ frame body, link wire = ok (.Ok frame) → payload frame = some body → direct body.val = true) :
    strict wire = (do let compatible ← legacy wire; ok (strictResult compatible)) :=
  at_link_agreement wire fun frame body linked hasBody =>
    public_application_agrees body (ordinary frame body linked hasBody)

def directLink : ProductionWired.Prediction → Bool
  | .payload _ _ _ bytes => direct bytes
  | .exact (.Ok frame) => (payload frame).all (fun body => direct body.val)
  | .exact (.Err _) => true

theorem from_wire (wire : Slice U8) (ordinary : directLink (ProductionWired.predict wire.val) = true) :
    strict wire = (do let compatible ← legacy wire; ok (strictResult compatible)) := by
  apply at_link wire
  intro frame body parsed hasBody
  have spec := ProductionWired.parse_correct ProductionWiredStd.slice_fold wire rfl rfl
  change link wire ⦃ (ProductionWired.predict wire.val).agrees ⦄ at spec
  rw [parsed, spec_ok] at spec
  cases predicted : ProductionWired.predict wire.val with
  | exact result =>
    rw [predicted] at spec ordinary
    change _ = _ at spec
    subst result
    simpa [directLink, hasBody] using ordinary
  | payload control function address bytes =>
    rw [predicted] at spec ordinary
    change ProductionWired.carries control function address bytes (.Ok frame) at spec
    change direct bytes = true at ordinary
    cases frame <;> simp [ProductionWiredRoot.payload] at hasBody
    all_goals
      subst body
      simpa [spec.2.2.2] using ordinary

#print axioms from_wire
#print axioms public_application_agrees
#print axioms at_link

end ProductionWiredStrictCompatibility
