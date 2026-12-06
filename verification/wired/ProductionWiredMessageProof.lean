import ProductionWiredPayloadProof
import WiredMessagePublicProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer
open application_message m_bus_core ProductionWiredRoot

namespace ProductionWiredMessage

def packetAgrees (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (bytes : List U8) (result : Slice U8 → Result Application) : Prop :=
  ∃ frame body, ProductionWired.carries control function address bytes (.Ok frame) ∧
    payload frame = some body ∧ body.val = bytes ∧ parse strict wire = (do
      let decoded ← result body
      ok (ProductionWiredPayload.packetResult strict frame decoded))

private theorem of_application (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (bytes : List U8) (result : Slice U8 → Result Application)
    (link : ProductionWired.predict wire.val = .payload control function address bytes)
    (decoded : ∀ body : Slice U8, body.val = bytes →
      (if strict then parse_application_layer_strict_afl body else parse_application_layer body) = result body) :
    packetAgrees wire strict control function address bytes result := by
  obtain ⟨frame, body, fields, payload, exactBytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address bytes link
  refine ⟨frame, body, fields, payload, exactBytes, ?_⟩
  have applied := decoded body exactBytes
  have dispatch : (if strict then parse_application_layer_strict_afl body else parse_application_layer body) =
      ProductionApplicationEntry.outcome body strict := by
    cases strict
    · exact ProductionApplicationEntry.compatible_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
    · exact ProductionApplicationEntry.strict_afl_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
  rw [dispatch] at applied
  rwa [applied] at ran

theorem command_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (information : ControlInformation) (protocol : ApplicationProtocol)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (selected : ProductionMessage.expectedControl ci = some (information, protocol)) :
    packetAgrees wire strict control function address (ci :: tail)
      (fun body => ok (ProductionMessage.wrapped (ProductionMessage.noHeader protocol body))) := by
  apply of_application _ _ _ _ _ _ _ link
  intro body bytes
  exact ProductionMessage.public_no_header body strict ci information protocol (by simp [bytes]) selected

theorem format_or_compact_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (tail : List U8) (protocol : ApplicationProtocol)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (selected : (ci = 0x69#u8 ∧ protocol = .Format) ∨ (ci = 0x79#u8 ∧ protocol = .Compact)) :
    packetAgrees wire strict control function address (ci :: tail) (ProductionMessage.validatedFrame ci protocol) := by
  apply of_application _ _ _ _ _ _ _ link
  intro body bytes
  exact ProductionMessage.validated_frame_from_wire body strict ci protocol (by simp [bytes]) selected

theorem transport_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8) (kind : ProductionMessage.TransportFrame)
    (link : ProductionWired.predict wire.val = .payload control function address (kind.fields.1 :: tail)) :
    packetAgrees wire strict control function address (kind.fields.1 :: tail)
      (fun body => ProductionMessage.transportOutcome body kind) := by
  apply of_application _ _ _ _ _ _ _ link
  intro body bytes
  exact ProductionMessage.transport_frame_from_wire body strict kind (by simp [bytes])

#print axioms command_from_wire
#print axioms format_or_compact_from_wire
#print axioms transport_from_wire

end ProductionWiredMessage
