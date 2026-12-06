import ProductionWiredPayloadProof
import WiredResetSubcode

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot ProductionApplicationEntry

namespace ProductionWiredReset

export ProductionResetSubcode (subcodeFields)

theorem from_wire (wire : Slice U8) (strict : Bool) (control byte : U8) (function : Function) (address : Address)
    (tail : List U8) (link : ProductionWired.predict wire.val = .payload control function address (0x50#u8 :: byte :: tail)) :
    ∃ frame subcode, ProductionWired.carries control function address (0x50#u8 :: byte :: tail) (.Ok frame) ∧
      subcodeFields subcode = some (byte.val / 16, byte) ∧
      parse strict wire = ok (.Ok ⟨frame, some (.ResetAtApplicationLevel subcode), none, none⟩) := by
  obtain ⟨frame, body, fields, _, source, parsed⟩ := ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  have selected : controlOutcome body 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl
  have checked := ProductionResetSubcode.subcode_exact byte
  cases got : ApplicationResetSubcode.from byte with
  | div => simp [got] at checked
  | vis _ _ => simp [got] at checked
  | ret subcode =>
    rw [got, spec_ok] at checked
    refine ⟨frame, subcode, fields, checked, ?_⟩
    simpa [ProductionApplicationEntry.outcome, source, selected, route, got, ProductionWiredPayload.packetResult,
      RootRecordSelection.selectedRecords] using parsed

theorem missing_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function) (address : Address)
    (link : ProductionWired.predict wire.val = .payload control function address [0x50#u8]) :
    ∃ frame, ProductionWired.carries control function address [0x50#u8] (.Ok frame) ∧
      parse strict wire = ok (if allowsEmptyReset then .Ok ⟨frame, some (.ResetAtApplicationLevel .Unspecified), none, none⟩
        else if strict then .Err (.ApplicationLayerError .InsufficientData)
        else .Ok ⟨frame, none, none, some .InsufficientData⟩) := by
  obtain ⟨frame, body, fields, _, source, parsed⟩ := ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  have selected : controlOutcome body 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl
  refine ⟨frame, fields, ?_⟩
  cases strict <;> simpa [ProductionApplicationEntry.outcome, source, selected, route, emptyReset, allowsEmptyReset,
    ProductionWiredPayload.packetResult, RootRecordSelection.selectedRecords] using parsed

#print axioms from_wire
#print axioms missing_from_wire

end ProductionWiredReset
