import ProductionWirelessRecordIteratorProof
import WirelessRecordDifeErrorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wireless_mbus_link_layer
open m_bus_application_layer data_information data_record variable_user_data m_bus_core
open ProductionWirelessDispatch ProductionWirelessNoTransport ProductionWirelessRecordIterator
open ProductionWirelessWireApplication

open ProductionRecordDifeError

namespace ProductionWirelessRecordError

theorem raw_from_wire (wire : Slice U8) (frame : WirelessFrame) (head : U8) (tail : List U8)
    (decoded : link wire = ok (.Ok frame))
    (plain : frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8)
    (bytes : (recordBytes frame).val = head :: tail) (ordinary : head.val % 16 ≠ 15)
    (extended : ProductionDib.continued head = true)
    (bad : 10 < extensionWidth tail ∨ tail.length < extensionWidth tail) :
    legacy wire = ok (.Ok (packet frame)) ∧
      ProductionWirelessDispatch.strict wire = ok (.Ok (packet frame)) ∧
      (packet frame).data_records = some (records frame) ∧
      ProductionRecordIterator.next (records frame) =
        ok (some (.Err (extensionError tail)), { records frame with offset := (recordBytes frame).len }) := by
  obtain ⟨compatible, strict⟩ := raw_public wire frame decoded plain
  exact ⟨compatible, strict, rfl, first_error (recordBytes frame) head tail bytes ordinary extended bad⟩

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame →
        (frame.data.val.head? = some 0x51#u8 ∨ frame.data.val.head? = some 0x78#u8) →
        ∀ head tail, (recordBytes frame).val = head :: tail →
        head.val % 16 ≠ 15 → ProductionDib.continued head = true →
        (10 < extensionWidth tail ∨ tail.length < extensionWidth tail) →
        ∀ strict, normalizedApplication data buffer strict = ok (.Ok (packet frame)) ∧
          (packet frame).data_records = some (records frame) ∧
          ProductionRecordIterator.next (records frame) =
            ok (some (.Err (extensionError tail)), { records frame with offset := (recordBytes frame).len }) := by
  obtain ⟨wire, written, decoded, bytes, link, application⟩ := normalized_public data buffer
  refine ⟨wire, written, decoded, bytes, link, ?_⟩
  intro frame selected header head tail body ordinary extended bad strict
  exact ⟨application frame selected header strict, rfl,
    first_error (recordBytes frame) head tail body ordinary extended bad⟩

#print axioms raw_from_wire
#print axioms normalized_from_wire

end ProductionWirelessRecordError
