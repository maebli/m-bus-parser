import ProductionStrictAdmission
import ProductionWirelessWireApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data m_bus_application_layer wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessStrictAdmission

private theorem after_link (decoded : core.result.Result WirelessFrame FrameError) (packet : Packet)
    (success : outcomeWith ProductionRootApplication.assembly (ok decoded) true = ok (.Ok packet)) :
    outcomeWith ProductionRootApplication.assembly (ok decoded) false = ok (.Ok packet) := by
  cases decoded with
  | Err _ => simp [outcomeWith] at success
  | Ok frame =>
    unfold outcomeWith ProductionRootApplication.assembly at *
    cases onlyEll : ellOnly frame.control_field frame.data.val with
    | some format =>
      cases header : ExtendedLinkProof.expected format frame.data.val.tail with
      | Err error => simp [onlyEll, header, packetOf, require] at success
      | Ok info => simpa [onlyEll, header, packetOf, require] using success
    | none =>
      obtain ⟨strictResult, read⟩ := ProductionWiredEnvelopeReturn.all_application_inputs
        (ProductionWiredMessageReturn.leaf_returns ProductionMessageClosure.message_returns) frame.data true
      have st := read
      rw [ProductionPublicDispatch.exact] at st
      cases strictResult with
      | Err _ => simp [onlyEll, st, packetOf, require] at success
      | Ok value =>
        have same := ProductionStrictAdmission.accepted_on_every_body frame.data value read
        rw [ProductionPublicDispatch.exact] at same
        simpa [onlyEll, st, same, packetOf, require] using success

theorem raw (wire : Slice U8) (packet : Packet)
    (accepted : ProductionWirelessDispatch.strict wire = ok (.Ok packet)) : legacy wire = ok (.Ok packet) := by
  obtain ⟨decoded, _, compatible, strict⟩ := public_raw wire
  exact compatible.trans (after_link decoded packet (strict.symm.trans accepted))

theorem normalized (wire buffer : Slice U8) (packet : Packet)
    (accepted : normalizedApplication wire buffer true = ok (.Ok packet)) :
    normalizedApplication wire buffer false = ok (.Ok packet) := by
  obtain ⟨_, _, decoded, _, _, _, result⟩ := normalized_from_wire wire buffer
  exact (result false).trans (after_link decoded packet ((result true).symm.trans accepted))

#print axioms raw
#print axioms normalized

end ProductionWirelessStrictAdmission
