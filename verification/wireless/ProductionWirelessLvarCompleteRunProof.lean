import ProductionWirelessCompleteRunProof
import VariableIntegerExtentOnWireless

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessCompleteRun

namespace ProductionWirelessLvarCompleteRun

theorem raw_from_wire (data : Slice U8) (strict : Bool) (packet : Packet)
    (returned : (if strict then ProductionWirelessDispatch.strict data else legacy data) = ok (.Ok packet)) :
    PacketRun packet :=
  ProductionWirelessCompleteRun.raw_from_wire
    (field_stages ProductionWiredVariableIntegerExtent.extent) data strict packet returned

theorem crc_free_from_wire (data : Slice U8) (packet : Packet)
    (returned : crcFree data = ok (.Ok packet)) : PacketRun packet :=
  ProductionWirelessCompleteRun.crc_free_from_wire
    (field_stages ProductionWiredVariableIntegerExtent.extent) data packet returned

theorem normalized_from_wire (data buffer : Slice U8) (strict : Bool) (packet : Packet)
    (returned : normalizedApplication data buffer strict = ok (.Ok packet)) :
    PacketRun packet :=
  ProductionWirelessCompleteRun.normalized_from_wire
    (field_stages ProductionWiredVariableIntegerExtent.extent) data buffer strict packet returned

theorem accepted_format_a_from_wire (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      (∀ packet, crcFree wire = ok (.Ok packet) → PacketRun packet) ∧
      (∀ strict packet, normalizedApplication data buffer strict = ok (.Ok packet) → PacketRun packet) :=
  ProductionWirelessCompleteRun.accepted_format_a_from_wire
    (field_stages ProductionWiredVariableIntegerExtent.extent) data buffer format integrity capacity

#print axioms raw_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessLvarCompleteRun
