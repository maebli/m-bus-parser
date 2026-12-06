import ProductionWirelessSignedRecordProof
import ProductionWirelessTransportIteratorProof
import ProductionTransportSignedSelectionProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_application_layer
open ProductionWirelessDispatch ProductionWirelessTransportResult ProductionWirelessTransportIterator
open ProductionWirelessWireApplication ProductionTransportPayload
open ProductionSignedRecord

namespace ProductionWirelessTransportSigned

abbrev streamAgrees (packet : Packet) :=
  ProductionTransportSignedSelection.streamAgrees packet.data_records

theorem short_stream (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci access status low high : U8)
    (tail payload : List U8) (outer : frame.data.val = ci :: tail)
    (supported : ProductionShortApplication.ShortCI ci)
    (body : frame.data.val.drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload)
    (readings : List SignedReading) (suffix : List U8)
    (source : wireEncrypted low high = false → payload = wireBytes readings ++ suffix) :
    ∃ packet header bytes, read strict = ok (.Ok packet) ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      bytes.val = payload ∧ streamAgrees packet bytes false (wireEncrypted low high) readings suffix := by
  obtain ⟨packet, header, bytes, output, block, exactBytes, selected⟩ :=
    short_payload frame read handled strict ci access status low high tail payload outer supported body
  exact ⟨packet, header, bytes, output, block, exactBytes,
    ProductionTransportSignedSelection.stream packet.data_records bytes false (wireEncrypted low high) readings suffix selected
      (fun clear => exactBytes.trans (source clear))⟩

theorem long_stream (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci : U8) (control : ControlInformation)
    (order : Bool) (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (wire : frame.data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: payload)
    (supported : ProductionLongApplication.Route ci control order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification)
    (readings : List SignedReading) (suffix : List U8)
    (source : wireEncrypted low high = false → payload = wireBytes readings ++ suffix) :
    ∃ packet header bytes, read strict = ok (.Ok packet) ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      bytes.val = payload ∧ streamAgrees packet bytes order (wireEncrypted low high) readings suffix := by
  obtain ⟨packet, header, bytes, output, block, exactBytes, selected⟩ :=
    long_payload frame read handled strict ci control order a b c d m0 m1 version device access status low high
      payload wire supported identity
  exact ⟨packet, header, bytes, output, block, exactBytes,
    ProductionTransportSignedSelection.stream packet.data_records bytes order (wireEncrypted low high) readings suffix selected
      (fun clear => exactBytes.trans (source clear))⟩

inductive HeaderRoute (frame : WirelessFrame) : List U8 → Bool → U8 → U8 → Prop where
  | short {ci access status low high : U8} {tail payload : List U8}
      (outer : frame.data.val = ci :: tail)
      (supported : ProductionShortApplication.ShortCI ci)
      (body : frame.data.val.drop (ProductionShortApplication.headerStart ci).val =
        access :: status :: low :: high :: payload) :
      HeaderRoute frame payload false low high
  | long {ci : U8} {control : ControlInformation} {order : Bool}
      {a b c d m0 m1 version device access status low high : U8} {payload : List U8}
      {identification : Nat}
      (wire : frame.data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
        access :: status :: low :: high :: payload)
      (supported : ProductionLongApplication.Route ci control order)
      (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
        .ok identification) :
      HeaderRoute frame payload order low high

def carriesPayload (packet : Packet) (bytes : Slice U8) : Prop :=
  (∃ header, packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes)) ∨
    (∃ header, packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes))

def StreamRoutes (read : Bool → Result (core.result.Result Packet MbusError)) (frame : WirelessFrame) : Prop :=
  ∀ strict payload order low high readings suffix,
    HeaderRoute frame payload order low high →
    (wireEncrypted low high = false → payload = wireBytes readings ++ suffix) →
    ∃ packet bytes, read strict = ok (.Ok packet) ∧ carriesPayload packet bytes ∧
      bytes.val = payload ∧ streamAgrees packet bytes order (wireEncrypted low high) readings suffix

theorem routes (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) : StreamRoutes read frame := by
  intro strict payload order low high readings suffix header source
  cases header with
  | short outer supported body =>
    obtain ⟨packet, header, bytes, returned, block, exactBytes, seen⟩ :=
      short_stream frame read handled strict _ _ _ _ _ _ _ outer supported body readings suffix source
    exact ⟨packet, bytes, returned, Or.inl ⟨header, block⟩, exactBytes, seen⟩
  | long wire supported identity =>
    obtain ⟨packet, header, bytes, returned, block, exactBytes, seen⟩ :=
      long_stream frame read handled strict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wire supported identity
        readings suffix source
    exact ⟨packet, bytes, returned, Or.inr ⟨header, block⟩, exactBytes, seen⟩

theorem raw_from_wire (data : Slice U8) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      ∀ frame, decoded = .Ok frame →
        StreamRoutes (fun strict => if strict then ProductionWirelessDispatch.strict data else legacy data) frame := by
  obtain ⟨decoded, link, handle⟩ := ProductionWirelessTransportResult.public_raw data
  exact ⟨decoded, link, fun frame chosen => routes frame _ (handle frame chosen)⟩

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame → StreamRoutes (normalizedApplication data buffer) frame := by
  obtain ⟨wire, written, decoded, bytes, link, handle⟩ :=
    ProductionWirelessTransportResult.normalized_from_wire data buffer
  exact ⟨wire, written, decoded, bytes, link, fun frame chosen => routes frame _ (handle frame chosen)⟩

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        StreamRoutes (fun strict => if strict then normalizedApplication data buffer true else crcFree wire) frame := by
  obtain ⟨wire, written, decoded, bytes, suffix, link, handle⟩ :=
    ProductionWirelessTransportResult.accepted_format_a_from_wire data buffer format integrity capacity
  exact ⟨wire, written, decoded, bytes, suffix, link, fun frame chosen => routes frame _ (handle frame chosen)⟩

#print axioms short_stream
#print axioms long_stream
#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessTransportSigned
