import ProductionWiredAflTransportMessageProof
import WiredFormatPaddingProof
import WiredCompactHeaderProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer
open m_bus_core application_message compact ProductionWiredRoot

namespace ProductionWiredAflFormatCompact

abbrev Application := ProductionAuthentication.Application

inductive Kind
  | format
  | compact

def Kind.ci : Kind → U8
  | .format => 0x69#u8
  | .compact => 0x79#u8

def Kind.protocol : Kind → ApplicationProtocol
  | .format => .Format
  | .compact => .Compact

theorem compact_payload (data : Slice U8) :
    ApplicationMessage.proof_message_payload .Compact data ⦃ result =>
      ∃ decoded, ProductionCompactHeaderProof.agrees data.val decoded ∧
        result = (match decoded with
          | .Err error => .Err error
          | .Ok frame => .Ok (.Compact frame)) ⦄ := by
  simp only [ApplicationMessage.proof_message_payload, ApplicationMessage.proof_compact_payload]
  apply spec_bind (ProductionCompactHeaderProof.parse_correct data)
  intro decoded agrees
  cases decoded <;> exact (spec_ok _).mpr ⟨_, agrees, rfl⟩

theorem format_payload (data : Slice U8)
    (valid : List U8 → Bool) (descriptors : ProductionFormatFrame.DescriptorLaw valid) :
    ApplicationMessage.proof_message_payload .Format data ⦃ result =>
      ∃ decoded, ProductionFormatFrame.agrees valid data.val decoded ∧
        result = (match decoded with
          | .Err error => .Err error
          | .Ok frame => .Ok (.Format frame)) ⦄ := by
  simp only [ApplicationMessage.proof_message_payload, ApplicationMessage.proof_format_payload]
  apply spec_bind (ProductionFormatFrame.parse_correct data valid descriptors ProductionFormatMessage.padding_exact)
  intro decoded agrees
  cases decoded <;> exact (spec_ok _).mpr ⟨_, agrees, rfl⟩

def rejection {α : Type} : core.result.Result α ApplicationLayerError → Application
  | .Err error => .Err error
  | .Ok _ => .Err ProductionAflFinish.Failure

noncomputable def expected (kind : Kind) (bytes : Slice U8) : Result Application := do
  match kind with
  | .format =>
    let decoded ← FormatFrame.parse bytes
    ok (rejection decoded)
  | .compact =>
    let decoded ← CompactFrame.parse bytes
    ok (rejection decoded)

private theorem decoded (kind : Kind) (outer inner : Slice U8) :
    (do
      let application ← ProductionMessage.validatedFrame kind.ci kind.protocol inner
      ok (ProductionWiredAflTransportMessage.finish outer application)) = expected kind (inner.drop 1#usize) := by
  cases kind <;>
    simp [Kind.ci, Kind.protocol, ProductionMessage.validatedFrame, expected, ApplicationMessage.proof_message_payload,
      ApplicationMessage.proof_format_payload, ApplicationMessage.proof_compact_payload, Std.bind_assoc]
  all_goals
    congr 1
    funext result
    cases result <;>
      simp [rejection, ProductionWiredAflTransportMessage.finish, ProductionAflFinish.attach,
        ProductionAflFinish.selectedHeader]

theorem compact_exact (data : Slice U8) :
    expected .compact data =
      ok (if data.val.length < 4 then .Err .InsufficientData else .Err ProductionAflFinish.Failure) := by
  unfold expected
  have checked := ProductionCompactHeaderProof.parse_correct data
  generalize evaluation : CompactFrame.parse data = result at checked ⊢
  cases result using Result.cases with
  | div => simp at checked
  | vis e k => simp at checked
  | ret actual =>
    rw [spec_ok] at checked
    rcases wire : data.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals simp only [wire, ProductionCompactHeaderProof.agrees] at checked
    all_goals try (rw [checked]; simp [rejection])
    cases actual <;> simp_all [rejection]

def FormatAgrees (valid : List U8 → Bool) (bytes : List U8) (application : Application) : Prop :=
  ∃ decoded, ProductionFormatFrame.agrees valid bytes decoded ∧ application = rejection decoded

theorem format_exact (valid : List U8 → Bool) (descriptors : ProductionFormatFrame.DescriptorLaw valid)
    (data : Slice U8) :
    expected .format data ⦃ FormatAgrees valid data.val ⦄ := by
  unfold expected
  apply spec_bind (ProductionFormatFrame.parse_correct data valid descriptors ProductionFormatMessage.padding_exact)
  intro decoded checked
  exact (spec_ok _).mpr ⟨decoded, checked, rfl⟩

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields kind nestedTail,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = kind.ci :: nestedTail →
        parse strict wire = (do
          let application ← expected kind ((ProductionAflNested.transportSlice fields.transport).drop 1#usize)
          ok (ProductionWiredPayload.packetResult strict frame application)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header kind nestedTail accepted transport
  let input := ProductionAflNested.transportSlice header.transport
  have inner : input.val = kind.ci :: nestedTail :=
    (ProductionAflNested.accepted_transport_bytes body strict header accepted).trans transport
  have head : input.val.head? = some kind.ci := by simp [inner]
  have ordinary : kind.ci ≠ 0x90#u8 := by cases kind <;> decide
  have selected : (kind.ci = 0x69#u8 ∧ kind.protocol = .Format) ∨ (kind.ci = 0x79#u8 ∧ kind.protocol = .Compact) := by
    cases kind
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have nested := ProductionMessage.validated_frame_from_wire input strict kind.ci kind.protocol head selected
  have applied : UserDataBlock.parse input strict = ProductionMessage.validatedFrame kind.ci kind.protocol input := by
    cases strict <;> exact nested
  have routed := ProductionAflNested.inner_exact input strict kind.ci head ordinary
  rw [ProductionAflNested.outcome, accepted] at ran
  simp only at ran
  rw [← routed, applied] at ran
  let pack := fun (program : Result Application) => do
    let decoded ← program
    ok (ProductionWiredPayload.packetResult strict frame decoded)
  have same : (do
      let decoded ← ProductionMessage.validatedFrame kind.ci kind.protocol input
      match decoded with
      | .Err error => ok (.Err error)
      | .Ok block => ok (ProductionAflFinish.attach body block)) =
      (do
        let decoded ← ProductionMessage.validatedFrame kind.ci kind.protocol input
        ok (ProductionWiredAflTransportMessage.finish body decoded)) := by
    congr 1
    funext value
    cases value <;> rfl
  exact ran.trans (congrArg pack (same.trans (decoded kind body input)))

#print axioms compact_payload
#print axioms format_payload
#print axioms compact_exact
#print axioms format_exact
#print axioms from_wire

end ProductionWiredAflFormatCompact
