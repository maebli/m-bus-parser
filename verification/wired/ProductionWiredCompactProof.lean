import ProductionWiredMessageProof
import WiredCompactHeaderProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer application_message m_bus_core compact ProductionWiredRoot

namespace ProductionWiredCompact

abbrev Outcome := core.result.Result CompactFrame ApplicationLayerError

def applicationResult (body : Slice U8) : Outcome → Application
  | .Err error => .Err error
  | .Ok _ => .Ok (.ApplicationMessage ⟨0x79#u8, .Compact, .None, none, none, body.drop 1#usize⟩)

private theorem decode (body : Slice U8) :
    ProductionMessage.validatedFrame 0x79#u8 .Compact body = (do
      let result ← CompactFrame.parse (body.drop 1#usize)
      ok (applicationResult body result)) := by
  simp [ProductionMessage.validatedFrame, ApplicationMessage.proof_message_payload,
    ApplicationMessage.proof_compact_payload]
  congr 1
  funext result
  cases result <;> simp [applicationResult]

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x79#u8 :: tail)) :
    ∃ frame body decoded, ProductionWired.carries control function address (0x79#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x79#u8 :: tail ∧
      CompactFrame.parse (body.drop 1#usize) = ok decoded ∧ ProductionCompactHeaderProof.agrees tail decoded ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (applicationResult body decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ := ProductionWiredMessage.format_or_compact_from_wire
    wire strict control 0x79#u8 function address tail .Compact link (Or.inr ⟨rfl, rfl⟩)
  rw [decode] at ran
  have model := ProductionCompactHeaderProof.parse_correct (body.drop 1#usize)
  cases got : CompactFrame.parse (body.drop 1#usize) with
  | div => simp [got] at model
  | vis _ _ => simp [got] at model
  | ret decoded =>
    refine ⟨frame, body, decoded, fields, hasBody, bytes, got, ?_, ?_⟩
    · rw [got, spec_ok] at model
      simpa [bytes, Slice.drop] using model
    · simpa [got] using ran

#print axioms from_wire

end ProductionWiredCompact
