import ProductionCiRecognitionProof
import ProductionWiredPayloadProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer
open m_bus_application_layer m_bus_core ProductionWiredRoot

namespace ProductionWiredUnsupportedControl

theorem from_wire (wire : Slice U8) (control ci : U8) (function : Function) (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (unknown : ProductionCiRecognition.recognized ci.val = false) :
    ∃ frame, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      parse false wire = ok (.Ok ⟨frame, none, none, some (.InvalidControlInformation ci)⟩) ∧
      parse true wire = ok (.Err (.ApplicationLayerError (.InvalidControlInformation ci))) := by
  obtain ⟨frame, body, fields, payload, bytes, legacy⟩ := ProductionWiredPayload.payload_from_wire wire false control function address _ link
  obtain ⟨other, otherBody, otherFields, _, otherBytes, strict⟩ := ProductionWiredPayload.payload_from_wire wire true control function address _ link
  rw [ProductionCiRecognition.rejected_application body false ci tail bytes unknown] at legacy
  rw [ProductionCiRecognition.rejected_application otherBody true ci tail otherBytes unknown] at strict
  exact ⟨frame, fields, by simpa [ProductionWiredPayload.packetResult] using legacy, by simpa [ProductionWiredPayload.packetResult] using strict⟩

#print axioms from_wire

end ProductionWiredUnsupportedControl
