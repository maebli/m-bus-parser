import ProductionWirelessWireApplicationProof
import EnvelopeReturnOnWireless
import MessageReturnOnWireless

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_application_layer m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWiredEnvelopeReturn

namespace ProductionWirelessEnvelopeReturn

def ApplicationReturns : Prop := ∀ (body : Slice U8) (strict : Bool),
  Returns (UserDataBlock.parse body strict)

private theorem assembly (application : ApplicationReturns) (frame : WirelessFrame) (strict : Bool) :
    Returns (ProductionRootApplication.assembly frame strict) := by
  unfold ProductionRootApplication.assembly
  cases ellOnly frame.control_field frame.data.val with
  | none =>
    obtain ⟨decoded, returned⟩ := application frame.data strict
    rw [ProductionPublicDispatch.exact] at returned
    rw [returned, bind_ok]
    exact ⟨_, rfl⟩
  | some format =>
    change Returns (match ExtendedLinkProof.expected format (frame.data.val.drop 1) with
      | .Ok (ell, _) => ok (packetOf frame (.Ok (.ExtendedLinkLayerOnly ell)))
      | .Err error => ok (packetOf frame (.Err error)))
    cases ExtendedLinkProof.expected format (frame.data.val.drop 1) with
    | Err error => exact ⟨_, rfl⟩
    | Ok fields =>
      rcases fields with ⟨ell, width⟩
      exact ⟨_, rfl⟩

private theorem outcome_returns (application : ApplicationReturns)
    (decoded : core.result.Result WirelessFrame FrameError) (strict : Bool) :
    Returns (outcomeWith ProductionRootApplication.assembly (ok decoded) strict) := by
  cases decoded with
  | Err error => simp [outcomeWith, Returns]
  | Ok frame =>
    obtain ⟨packet, returned⟩ := assembly application frame strict
    simp only [outcomeWith, bind_ok, returned]
    cases strict <;> exact ⟨_, rfl⟩

theorem public_raw (application : ApplicationReturns) (data : Slice U8) (strict : Bool) :
    Returns (if strict then ProductionWirelessDispatch.strict data else legacy data) := by
  obtain ⟨decoded, _, compatible, required⟩ := ProductionWirelessWireApplication.public_raw data
  cases strict
  · simpa only [Bool.false_eq_true, ↓reduceIte, compatible] using outcome_returns application decoded false
  · simpa only [↓reduceIte, required] using outcome_returns application decoded true

theorem public_normalized (application : ApplicationReturns) (data buffer : Slice U8) (strict : Bool) :
    Returns (normalizedApplication data buffer strict) := by
  obtain ⟨_, _, decoded, _, _, _, parsed⟩ := ProductionWirelessWireApplication.normalized_from_wire data buffer
  rw [parsed]
  exact outcome_returns application decoded strict

theorem public_crc_free (application : ApplicationReturns) (data : Slice U8) :
    Returns (crcFree data) := by
  obtain ⟨decoded, _, parsed⟩ := ProductionRootApplication.from_wire data false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  change crcFree data = _ at parsed
  rw [parsed]
  exact outcome_returns application decoded false

theorem application_of_messages (messages : ProductionWiredMessageReturn.MessageReturns) :
    ApplicationReturns :=
  ProductionWiredEnvelopeReturn.all_application_inputs (ProductionWiredMessageReturn.leaf_returns messages)

theorem raw_of_messages (messages : ProductionWiredMessageReturn.MessageReturns) (data : Slice U8) (strict : Bool) :
    Returns (if strict then ProductionWirelessDispatch.strict data else legacy data) :=
  public_raw (application_of_messages messages) data strict

theorem crc_free_of_messages (messages : ProductionWiredMessageReturn.MessageReturns) (data : Slice U8) :
    Returns (crcFree data) :=
  public_crc_free (application_of_messages messages) data

theorem normalized_of_messages (messages : ProductionWiredMessageReturn.MessageReturns)
    (data buffer : Slice U8) (strict : Bool) : Returns (normalizedApplication data buffer strict) :=
  public_normalized (application_of_messages messages) data buffer strict

#print axioms raw_of_messages
#print axioms crc_free_of_messages
#print axioms normalized_of_messages

end ProductionWirelessEnvelopeReturn
