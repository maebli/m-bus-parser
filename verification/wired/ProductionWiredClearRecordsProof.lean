import ProductionWiredPayloadProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer
open m_bus_application_layer m_bus_core ProductionWiredRoot

namespace ProductionWiredClearRecords

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function)
    (address : Address) (records : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: records))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) :
    ∃ frame body, ProductionWired.carries control function address (ci :: records) (.Ok frame) ∧
      payload frame = some body ∧ (body.drop 1#usize).val = records ∧
      parse strict wire = ok (.Ok ⟨frame, some (.VariableDataStructureWithoutTplHeader none (body.drop 1#usize)),
        some ⟨0#usize, body.drop 1#usize, false⟩, none⟩) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address (ci :: records) link
  refine ⟨frame, body, fields, hasBody, by simp [bytes, Slice.drop], ?_⟩
  have send : ProductionApplicationEntry.controlOutcome body 0x51#u8 = ok (.Ok .SendData) := rfl
  have response : ProductionApplicationEntry.controlOutcome body 0x78#u8 = ok (.Ok .ApplicationLayerNoTransport) := rfl
  rcases plain with rfl | rfl
  · simpa [ProductionApplicationEntry.outcome, bytes,
      send, ProductionApplicationEntry.route, ProductionWiredPayload.packetResult, RootRecordSelection.selectedRecords] using ran
  · simpa [ProductionApplicationEntry.outcome, bytes,
      response, ProductionApplicationEntry.route, ProductionWiredPayload.packetResult, RootRecordSelection.selectedRecords] using ran

#print axioms from_wire

end ProductionWiredClearRecords
