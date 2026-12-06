import ProductionEnvelopeReturnProof
import ProductionAflFixedReturnProof
import ProductionAflCommandReturnProof
import WiredShortIteratorProof
import WiredLongApplicationProof
import Mathlib.Tactic.FinCases

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open ProductionApplicationEntry ProductionWiredEnvelopeReturn

namespace ProductionWiredMessageReturn

def otherByte (ci : U8) : Bool :=
  !([0x50,0x51,0x52,0x5A,0x5B,0x72,0x73,0x76,0x77,0x78,0x7A,0x8C,0x8D,0x8E,0x90].contains ci.val ||
    0xA0 ≤ ci.val && ci.val ≤ 0xAF)

def messageControl : ControlInformation → Bool
  | .ResetAtApplicationLevel | .SendData | .ApplicationLayerNoTransport | .SelectSlave |
    .ResponseWithVariableDataStructure _ | .DataSentWithLongTransportLayer | .ResponseWithFixedDataStructure |
    .ApplicationLayerShortTransport | .DataSentWithShortTransportLayer |
    .ExtendedLinkLayerI | .ExtendedLinkLayerIII | .ExtendedLinkLayerII => false
  | _ => true

def allowed (ci : U8) (selected : core.result.Result ControlInformation ApplicationLayerError) : Bool :=
  match selected with
  | .Err _ => true
  | .Ok control => !otherByte ci || messageControl control

set_option maxHeartbeats 4500000 in
private theorem classifier (ci : U8) : ControlInformation.from ci ⦃ fun selected => allowed ci selected = true ⦄ := by
  obtain ⟨⟨n⟩⟩ := ci
  change Fin 256 at n
  fin_cases n <;> first
    | apply (spec_ok _).2; rfl
    | change (ok _ >>= _) ⦃ _ ⦄; rw [bind_tc_ok]; apply (spec_ok _).2; rfl

private theorem selected (data : Slice U8) (ci : U8) :
    controlOutcome data ci ⦃ fun result => allowed ci result = true ⦄ := by
  unfold controlOutcome
  split
  · split <;> first | exact classifier _ | exact (spec_ok _).2 rfl
  · split <;> first | exact classifier _ | exact (spec_ok _).2 rfl
  · exact classifier _

def MessageReturns : Prop := ∀ (body : Slice U8) (ci : U8) (tail : List U8) (control : ControlInformation),
  body.val = ci :: tail → otherByte ci = true → controlOutcome body ci = ok (.Ok control) →
    messageControl control = true → Returns (UserDataBlock.proof_dispatch_message body control)

private theorem dispatch_message (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (bytes : body.val = ci :: tail) (ordinary : Leaf ci) (other : otherByte ci = true)
    (messages : MessageReturns) : Returns (UserDataBlock.parse body strict) := by
  rw [ProductionPublicDispatch.exact]
  simp only [ProductionApplicationEntry.outcome, bytes, List.head?_cons, ordinary.2.2.2, ↓reduceIte]
  have checked := selected body ci
  cases run : controlOutcome body ci with
  | div => simp [run] at checked
  | vis _ _ => simp [run] at checked
  | ret selectedValue =>
    rw [run, spec_ok] at checked
    cases selectedValue with
    | Err error => exact ⟨.Err error, by simp⟩
    | Ok control =>
      have routes : messageControl control = true := by simpa [allowed, other] using checked
      have expect := messages body ci tail control bytes other run routes
      have same : route body strict ci control = UserDataBlock.proof_dispatch_message body control := by
        cases control <;> first | rfl | contradiction
      simpa [same] using expect

private theorem of_spec {α : Type} {run : Result α} {property : α → Prop}
    (checked : run ⦃ property ⦄) : Returns run := by
  cases result : run using Result.cases <;> simp_all [Returns]

theorem leaf_returns (messages : MessageReturns) : LeafReturns := by
  intro body strict ci tail bytes ordinary
  by_cases short : ProductionShortApplication.ShortCI ci
  · exact of_spec (ProductionShortIterator.public_correct body strict ci tail short bytes)
  by_cases fixed : ProductionFixedResponse.Supported ci
  · exact ProductionWiredAflFixed.returns body strict ci tail fixed bytes
  by_cases command : ci = 0x50#u8 ∨ ci = 0x51#u8 ∨ ci = 0x52#u8 ∨ ci = 0x78#u8
  · rcases command with rfl | rfl | rfl | rfl
    · exact ProductionWiredAflCommands.returns body strict .reset tail bytes
    · exact ProductionWiredAflCommands.returns body strict .sendData tail bytes
    · exact ProductionWiredAflCommands.returns body strict .selectAddress tail bytes
    · exact ProductionWiredAflCommands.returns body strict .noTransport tail bytes
  by_cases long : ci = 0x5B#u8 ∨ ci = 0x72#u8 ∨ ci = 0x76#u8
  · rcases long with rfl | rfl | rfl
    · exact of_spec (ProductionLongApplication.public_correct body strict _ _ _ .send tail bytes)
    · exact of_spec (ProductionLongApplication.public_correct body strict _ _ _ .little tail bytes)
    · exact of_spec (ProductionLongApplication.public_correct body strict _ _ _ .big tail bytes)
  apply dispatch_message body strict ci tail bytes ordinary _ messages
  simp only [ProductionShortApplication.ShortCI, ProductionFixedResponse.Supported, Leaf,
    ne_eq, UScalar.eq_equiv] at short fixed command long ordinary
  change ¬ (ci.val = 90 ∨ ci.val = 122 ∨ 160 ≤ ci.val ∧ ci.val ≤ 175) at short
  change ¬ (ci.val = 115 ∨ ci.val = 119) at fixed
  change ¬ (ci.val = 80 ∨ ci.val = 81 ∨ ci.val = 82 ∨ ci.val = 120) at command
  change ¬ (ci.val = 91 ∨ ci.val = 114 ∨ ci.val = 118) at long
  change ci.val ≠ 140 ∧ ci.val ≠ 141 ∧ ci.val ≠ 142 ∧ ci.val ≠ 144 at ordinary
  simp [otherByte]
  omega

#print axioms classifier

end ProductionWiredMessageReturn
