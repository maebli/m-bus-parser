import ProductionWiredMessageExactProof
import ProductionWiredFormatDescriptorsProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message
open m_bus_core compact mbus_data wired_mbus_link_layer ProductionWiredRoot ProductionWiredMessageExact

namespace ProductionWiredMessageFormat

def checkedBody (content : Slice U8) (decoded : Parsed FormatFrame) : Prop :=
  ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors content.val decoded ∧
    ∀ frame, decoded = .Ok frame → ProductionWiredFormat.descriptorCoverage frame

def packet (data : Slice U8) (ci : U8) (width : U8) (transport : TransportHeader)
    (decoded : Parsed FormatFrame) : Parsed UserDataBlock :=
  match decoded with
  | .Err error => .Err error
  | .Ok _ => wrap ⟨ci, .Format, transport, none, none, data.drop (start width)⟩

theorem clear_body (data : Slice U8) (ci : U8) (width : U8) (transport : TransportHeader)
    (header : ProductionMessageTransport.header (widen width) (data.drop 1#usize) ci = ok (.Ok transport))
    (fits : (start width).val ≤ data.val.length)
    (clear : ProductionMessageTransport.protection transport = false) :
    ∃ decoded, checkedBody (data.drop (start width)) decoded ∧
      message data ci .Format width = ok (packet data ci width transport decoded) := by
  have checked := ProductionWiredFormat.application_payload (data.drop (start width))
  generalize run : ApplicationMessage.proof_message_payload .Format (data.drop (start width)) = outcome at checked
  cases outcome using Result.cases with
  | div => simp at checked
  | vis error resume => simp at checked
  | ret result =>
    obtain ⟨decoded, agrees, coverage, outcome⟩ := (spec_ok _).mp checked
    refine ⟨decoded, ⟨agrees, coverage⟩, ?_⟩
    unfold message messageWith
    cases decoded <;> simp [header, fits, clear, run, outcome, packet]

theorem direct_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (ordinary : ci ≠ 0x90#u8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = ci :: tail ∧
      ∀ information width transport,
        ProductionApplicationEntry.controlOutcome body ci = ok (.Ok information) →
        protocolRoute information = some (.Format, width) →
        ProductionMessageTransport.header (widen width) (body.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ body.val.length →
        ProductionMessageTransport.protection transport = false →
        ∃ decoded, checkedBody (body.drop (start width)) decoded ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (packet body ci width transport decoded)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.direct_from_wire wire strict control ci function address tail ordinary link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro information width transport selected route header fits clear
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ := ran information selected (by simp [route])
  rw [route] at row
  cases row
  obtain ⟨decoded, checked, ranFormat⟩ := clear_body body ci width transport header fits clear
  exact ⟨decoded, checked, by simpa [ranFormat] using exactResult⟩

theorem nested_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci content information width transport,
        let input := ProductionAflNested.transportSlice fields.transport
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: content →
        ProductionApplicationEntry.controlOutcome input ci = ok (.Ok information) →
        protocolRoute information = some (.Format, width) →
        ProductionMessageTransport.header (widen width) (input.drop 1#usize) ci = ok (.Ok transport) →
        (start width).val ≤ input.val.length →
        ProductionMessageTransport.protection transport = false →
        ∃ decoded, checkedBody (input.drop (start width)) decoded ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
            (authenticated body (packet input ci width transport decoded))) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredMessageExact.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci content information width transport
  dsimp only
  intro accepted nested selected route decodedHeader fits clear
  obtain ⟨actualProtocol, actualWidth, row, exactResult⟩ :=
    ran header ci content information accepted nested selected (by simp [route])
  rw [route] at row
  cases row
  obtain ⟨decoded, checked, ranFormat⟩ :=
    clear_body (ProductionAflNested.transportSlice header.transport) ci width transport decodedHeader fits clear
  exact ⟨decoded, checked, by simpa [ranFormat] using exactResult⟩

#print axioms direct_from_wire
#print axioms nested_from_wire

end ProductionWiredMessageFormat
