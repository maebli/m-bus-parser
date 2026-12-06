import DescriptorRecordCoreOnWireless
import ProductionWirelessLvarCompleteRunProof
import ProductionWirelessAllReturnProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer
open ProductionDescriptorRecord ProductionWirelessCompleteRun ProductionWiredFieldExtent
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessDescriptorRecord

theorem extent (kind : m_bus_application_layer.data_information.DataFieldCoding) : CodingExtent kind := by
  apply ProductionWiredFixedFieldExtent.covered
  intro coding remaining
  cases coding <;> try contradiction
  · exact ProductionWiredReal32Extent.extent
  · exact ProductionWiredVariableIntegerExtent.extent

def PacketValues (packet : Packet) : Prop :=
  ∀ start, packet.data_records = some start → RecordValues start.data start.msb_first

theorem packet_values (packet : Packet) : PacketValues packet :=
  fun start _ => every_offset extent start.data start.msb_first

def Completes (run : Result (core.result.Result Packet MbusError)) : Prop :=
  ∃ result, run = ok result ∧ ∀ packet, result = .Ok packet → PacketRun packet ∧ PacketValues packet

theorem raw (wire : Slice U8) (strict : Bool) :
    Completes (if strict then ProductionWirelessDispatch.strict wire else legacy wire) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_raw wire strict
  exact ⟨result, returned, fun packet accepted =>
    ⟨ProductionWirelessLvarCompleteRun.raw_from_wire wire strict packet (accepted ▸ returned),
      packet_values packet⟩⟩

theorem crc_free (wire : Slice U8) : Completes (crcFree wire) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_crc_free wire
  exact ⟨result, returned, fun packet accepted =>
    ⟨ProductionWirelessLvarCompleteRun.crc_free_from_wire wire packet (accepted ▸ returned),
      packet_values packet⟩⟩

theorem normalized (wire buffer : Slice U8) (strict : Bool) :
    Completes (normalizedApplication wire buffer strict) := by
  obtain ⟨result, returned⟩ := ProductionWirelessAllReturn.public_normalized wire buffer strict
  exact ⟨result, returned, fun packet accepted =>
    ⟨ProductionWirelessLvarCompleteRun.normalized_from_wire wire buffer strict packet (accepted ▸ returned),
      packet_values packet⟩⟩

theorem accepted_format_a (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      Completes (crcFree wire) ∧ ∀ strict, Completes (normalizedApplication data buffer strict) := by
  obtain ⟨wire, written, decoded, bytes, suffix, frame, _, _⟩ :=
    ProductionWirelessLvarCompleteRun.accepted_format_a_from_wire data buffer format integrity capacity
  exact ⟨wire, written, decoded, bytes, suffix, frame, crc_free wire, normalized data buffer⟩

#print axioms raw
#print axioms crc_free
#print axioms normalized
#print axioms accepted_format_a

end ProductionWirelessDescriptorRecord
