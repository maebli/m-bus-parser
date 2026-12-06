import ProductionWiredTransportPayloadProof
import ProductionWiredReal32RecordProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_application_layer ProductionWiredRoot ProductionTransportPayload
open ProductionWiredReal32Record

namespace ProductionWiredTransportReal32

theorem long_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : m_bus_core.Function) (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high ::
        0x05#u8 :: code :: bytes))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification) (eligible : ProductionSignedRecord.Eligible code) :
    ∃ packet, parse strict wire = ok (.Ok packet) ∧
      if wireEncrypted low high then packet.data_records = none
      else ∃ records, packet.data_records = some records ∧ records.offset = 0#usize ∧
        records.msb_first = order ∧ records.data.val = 0x05#u8 :: code :: bytes ∧
        PayloadOutcome records code bytes := by
  obtain ⟨frame, packet, header, body, _, parsed, _, _, exactBytes, selected⟩ :=
    ProductionWiredTransportPayload.long_from_wire wire strict control ci function address route order
      a b c d m0 m1 version device access status low high _ link supported identity
  refine ⟨packet, parsed, ?_⟩
  cases encrypted : wireEncrypted low high
  · let records : DataRecords := ⟨0#usize, body, order⟩
    exact ⟨records, by simpa [encrypted, records] using selected, rfl, rfl, exactBytes,
      payload records code bytes (by simpa [records] using exactBytes) eligible⟩
  · simpa [encrypted] using selected

#print axioms long_from_wire

end ProductionWiredTransportReal32
