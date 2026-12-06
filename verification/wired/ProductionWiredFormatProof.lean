import ProductionWiredMessageProof
import WiredFormatPaddingProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer application_message m_bus_core compact ProductionWiredRoot

namespace ProductionWiredFormat

def applicationResult (body : Slice U8) : ProductionFormatFrame.Outcome → Application
  | .Err error => .Err error
  | .Ok _ => .Ok (.ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, body.drop 1#usize⟩)

private theorem decode (body : Slice U8) :
    ProductionMessage.validatedFrame 0x69#u8 .Format body = (do
      let result ← FormatFrame.parse (body.drop 1#usize)
      ok (applicationResult body result)) := by
  simp [ProductionMessage.validatedFrame, ApplicationMessage.proof_message_payload,
    ApplicationMessage.proof_format_payload]
  congr 1
  funext result
  cases result <;> simp [applicationResult]

theorem exact_result (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x69#u8 :: tail))
    (valid : List U8 → Bool) (descriptors : ProductionFormatFrame.DescriptorLaw valid) :
    ∃ frame body decoded, ProductionWired.carries control function address (0x69#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x69#u8 :: tail ∧
      FormatFrame.parse (body.drop 1#usize) = ok decoded ∧ ProductionFormatFrame.agrees valid tail decoded ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (applicationResult body decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ := ProductionWiredMessage.format_or_compact_from_wire
    wire strict control 0x69#u8 function address tail .Format link (Or.inl ⟨rfl, rfl⟩)
  rw [decode] at ran
  have model := ProductionFormatFrame.parse_correct (body.drop 1#usize) valid descriptors ProductionFormatMessage.padding_exact
  cases got : FormatFrame.parse (body.drop 1#usize) with
  | div => simp [got] at model
  | vis _ _ => simp [got] at model
  | ret decoded =>
    refine ⟨frame, body, decoded, fields, hasBody, bytes, got, ?_, ?_⟩
    · rw [got, spec_ok] at model
      simpa [bytes, Slice.drop] using model
    · simpa [got] using ran

theorem truncated (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x69#u8 :: tail))
    (short : tail.length < 3) :
    ∃ frame, ProductionWired.carries control function address (0x69#u8 :: tail) (.Ok frame) ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (.Err .InsufficientData)) := by
  obtain ⟨frame, body, fields, _, bytes, ran⟩ := ProductionWiredMessage.format_or_compact_from_wire
    wire strict control 0x69#u8 function address tail .Format link (Or.inl ⟨rfl, rfl⟩)
  rw [decode] at ran
  have missing := ProductionFormatFrame.short_input (body.drop 1#usize) (by simpa [Slice.drop, bytes] using short)
  exact ⟨frame, fields, by simpa [missing, applicationResult] using ran⟩

#print axioms exact_result
#print axioms truncated

end ProductionWiredFormat
