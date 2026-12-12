import ProductionStrictAdmission
import ProductionWirelessStrictHandoffProof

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

theorem accepted_format_a (data buffer : Slice U8) (frame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some frame))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (declared : U8) (wire : Slice U8) (compatible required : core.result.Result Packet MbusError),
      data.val.head? = some declared ∧
      wire.val = data.val.take 10 ++ ProductionWirelessStrictHandoff.fixedPayload data.val declared ∧
      crcFree wire = ok compatible ∧
      normalizedApplication data buffer false = ok compatible ∧
      normalizedApplication data buffer true = ok required ∧
      ∀ packet, required = .Ok packet → compatible = .Ok packet := by
  obtain ⟨declared, _, _, _, _, wire, _, _, header, _, payload, bytes, _, _, crc, parsed⟩ :=
    ProductionWirelessStrictHandoff.public_handoff data buffer frame accepted capacity
  obtain ⟨compatible, free⟩ := ProductionWirelessAllReturn.public_crc_free wire
  obtain ⟨required, strict⟩ := ProductionWirelessAllReturn.public_normalized data buffer true
  have same := (parsed false).trans (crc.symm.trans free)
  refine ⟨declared, wire, compatible, required, ?_, by rw [payload, bytes], free, same, strict, ?_⟩
  · simpa [List.head?_take] using congrArg List.head? header
  · intro packet success
    exact Result.ok_injective (same.symm.trans (normalized data buffer packet (success ▸ strict)))

#print axioms accepted_format_a
#print axioms raw
#print axioms normalized

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``accepted_format_a
  let unexpected := axioms.filter fun symbol => !standard.contains symbol
  unless unexpected.isEmpty do
    throwError "Unexpected wireless handoff axioms: {unexpected}"

end ProductionWirelessStrictAdmission
