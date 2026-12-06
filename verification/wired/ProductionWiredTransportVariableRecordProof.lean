import ProductionWiredTransportPayloadProof
import ProductionWiredVariableRecordProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_application_layer ProductionWiredRoot ProductionTransportPayload
open ProductionWiredVariableRecord

namespace ProductionWiredTransportVariableRecord

theorem short_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: 0x0D#u8 :: code :: bytes)
    (eligible : ProductionSignedRecord.Eligible code) :
    ∃ packet, parse strict wire = ok (.Ok packet) ∧
      if wireEncrypted low high then packet.data_records = none
      else ∃ input, packet.data_records = some ⟨0#usize, input, false⟩ ∧
        input.val = 0x0D#u8 :: code :: bytes ∧ BodyOutcome input false bytes := by
  obtain ⟨frame, packet, header, body, _, parsed, _, _, exactBytes, selected⟩ :=
    ProductionWiredTransportPayload.short_from_wire wire strict control ci function address
      access status low high tail _ link supported headerBytes
  refine ⟨packet, parsed, ?_⟩
  cases encrypted : wireEncrypted low high
  · exact ⟨body, by simpa [encrypted] using selected, exactBytes,
      ProductionWiredVariableRecord.payload body false code bytes exactBytes eligible⟩
  · simpa [encrypted] using selected

theorem long_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : m_bus_core.Function) (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high ::
        0x0D#u8 :: code :: bytes))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification) (eligible : ProductionSignedRecord.Eligible code) :
    ∃ packet, parse strict wire = ok (.Ok packet) ∧
      if wireEncrypted low high then packet.data_records = none
      else ∃ input, packet.data_records = some ⟨0#usize, input, order⟩ ∧
        input.val = 0x0D#u8 :: code :: bytes ∧ BodyOutcome input order bytes := by
  obtain ⟨frame, packet, header, body, _, parsed, _, _, exactBytes, selected⟩ :=
    ProductionWiredTransportPayload.long_from_wire wire strict control ci function address route order
      a b c d m0 m1 version device access status low high _ link supported identity
  refine ⟨packet, parsed, ?_⟩
  cases encrypted : wireEncrypted low high
  · exact ⟨body, by simpa [encrypted] using selected, exactBytes,
      ProductionWiredVariableRecord.payload body order code bytes exactBytes eligible⟩
  · simpa [encrypted] using selected

#print axioms short_from_wire
#print axioms long_from_wire

end ProductionWiredTransportVariableRecord
