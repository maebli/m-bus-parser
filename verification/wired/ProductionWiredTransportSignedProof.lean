import ProductionWiredTransportPayloadProof
import WiredTransportSignedSelectionProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_application_layer ProductionWiredRoot ProductionSignedRecord ProductionTransportPayload
open ProductionTransportSignedSelection

namespace ProductionWiredTransportSigned

theorem short_stream (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload)
    (readings : List SignedReading) (suffix : List U8)
    (source : wireEncrypted low high = false → payload = wireBytes readings ++ suffix) :
    ∃ frame packet header bytes, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      bytes.val = payload ∧ streamAgrees packet.data_records bytes false (wireEncrypted low high) readings suffix := by
  obtain ⟨frame, packet, header, bytes, physical, output, sameFrame, block, exactBytes, selected⟩ :=
    ProductionWiredTransportPayload.short_from_wire wire strict control ci function address
      access status low high tail payload link supported headerBytes
  exact ⟨frame, packet, header, bytes, physical, output, sameFrame, block, exactBytes,
    stream packet.data_records bytes false (wireEncrypted low high) readings suffix selected
      (fun clear => exactBytes.trans (source clear))⟩

theorem long_stream (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification)
    (readings : List SignedReading) (suffix : List U8)
    (source : wireEncrypted low high = false → payload = wireBytes readings ++ suffix) :
    ∃ frame packet header bytes,
      ProductionWired.carries control function address
        (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload)
        (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      bytes.val = payload ∧ streamAgrees packet.data_records bytes order (wireEncrypted low high) readings suffix := by
  obtain ⟨frame, packet, header, bytes, physical, output, sameFrame, block, exactBytes, selected⟩ :=
    ProductionWiredTransportPayload.long_from_wire wire strict control ci function address route order
      a b c d m0 m1 version device access status low high payload link supported identity
  exact ⟨frame, packet, header, bytes, physical, output, sameFrame, block, exactBytes,
    stream packet.data_records bytes order (wireEncrypted low high) readings suffix selected
      (fun clear => exactBytes.trans (source clear))⟩

#print axioms short_stream
#print axioms long_stream

end ProductionWiredTransportSigned
