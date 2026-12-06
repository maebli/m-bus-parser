import RecordRecoveryCoreOnWireless
import ProductionWirelessDescriptorRecordProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data
open m_bus_parser.wireless_mbus_link_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication ProductionWirelessCompleteRun
open ProductionRecordIterator ProductionRecordRecovery
open ProductionWirelessDescriptorRecord (PacketValues)

namespace ProductionWirelessRecordRecovery

def PacketRecovery (packet : Packet) : Prop :=
  ∀ start, packet.data_records = some start →
    ∀ offset, next {start with offset} ⦃ MetadataOutcome {start with offset} ⦄

theorem packet_recovery (packet : Packet) : PacketRecovery packet :=
  fun start _ offset => every_offset_with_metadata ProductionWirelessDescriptorRecord.extent {start with offset}

def Completes (run : Result (core.result.Result Packet MbusError)) : Prop :=
  ∃ result, run = ok result ∧ ∀ packet, result = .Ok packet →
    PacketRun packet ∧ PacketValues packet ∧ PacketRecovery packet

private theorem add_recovery {run : Result (core.result.Result Packet MbusError)}
    (checked : ProductionWirelessDescriptorRecord.Completes run) : Completes run := by
  obtain ⟨result, returned, records⟩ := checked
  refine ⟨result, returned, ?_⟩
  intro packet accepted
  obtain ⟨traversal, values⟩ := records packet accepted
  exact ⟨traversal, values, packet_recovery packet⟩

theorem raw (wire : Slice U8) (strict : Bool) :
    Completes (if strict then ProductionWirelessDispatch.strict wire else legacy wire) :=
  add_recovery (ProductionWirelessDescriptorRecord.raw wire strict)

theorem crc_free (wire : Slice U8) : Completes (crcFree wire) :=
  add_recovery (ProductionWirelessDescriptorRecord.crc_free wire)

theorem normalized (wire buffer : Slice U8) (strict : Bool) :
    Completes (normalizedApplication wire buffer strict) :=
  add_recovery (ProductionWirelessDescriptorRecord.normalized wire buffer strict)

theorem accepted_format_a (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      Completes (crcFree wire) ∧ ∀ strict, Completes (normalizedApplication data buffer strict) := by
  obtain ⟨wire, written, decoded, bytes, suffix, frame, crc, parsed⟩ :=
    ProductionWirelessDescriptorRecord.accepted_format_a data buffer format integrity capacity
  exact ⟨wire, written, decoded, bytes, suffix, frame, add_recovery crc,
    fun strict => add_recovery (parsed strict)⟩

def Predicts (rows : ProductionVifPrediction.HeadRows)
    (run : Result (core.result.Result Packet MbusError)) : Prop :=
  ∃ result, run = ok result ∧ ∀ packet, result = .Ok packet →
    PacketRun packet ∧ PacketValues packet ∧
      ∀ start, packet.data_records = some start →
        ∀ offset, next {start with offset} ⦃ PredictionOutcome rows {start with offset} ⦄

theorem predicts (rows : ProductionVifPrediction.HeadRows)
    {run : Result (core.result.Result Packet MbusError)} (checked : Completes run) :
    Predicts rows run := by
  obtain ⟨result, returned, packets⟩ := checked
  refine ⟨result, returned, fun packet admitted => ?_⟩
  obtain ⟨traversal, values, _⟩ := packets packet admitted
  exact ⟨traversal, values, fun start _ offset =>
    every_offset_with_prediction ProductionWirelessDescriptorRecord.extent rows {start with offset}⟩

theorem raw_prediction (rows : ProductionVifPrediction.HeadRows) (wire : Slice U8) (strict : Bool) :
    Predicts rows (if strict then ProductionWirelessDispatch.strict wire else legacy wire) :=
  predicts rows (raw wire strict)

theorem crc_free_prediction (rows : ProductionVifPrediction.HeadRows) (wire : Slice U8) :
    Predicts rows (crcFree wire) :=
  predicts rows (crc_free wire)

theorem normalized_prediction (rows : ProductionVifPrediction.HeadRows)
    (wire buffer : Slice U8) (strict : Bool) :
    Predicts rows (normalizedApplication wire buffer strict) :=
  predicts rows (normalized wire buffer strict)

theorem accepted_format_a_prediction (rows : ProductionVifPrediction.HeadRows) (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      Predicts rows (crcFree wire) ∧ ∀ strict, Predicts rows (normalizedApplication data buffer strict) := by
  obtain ⟨wire, written, decoded, bytes, suffix, frame, crc, parsed⟩ :=
    accepted_format_a data buffer format integrity capacity
  exact ⟨wire, written, decoded, bytes, suffix, frame, predicts rows crc, fun strict => predicts rows (parsed strict)⟩

theorem raw_primary (wire : Slice U8) (strict : Bool) :
    Predicts ProductionProcessedVifPrediction.primaryRows
      (if strict then ProductionWirelessDispatch.strict wire else legacy wire) :=
  raw_prediction ProductionProcessedVifPrediction.primaryRows wire strict

theorem crc_free_primary (wire : Slice U8) :
    Predicts ProductionProcessedVifPrediction.primaryRows (crcFree wire) :=
  crc_free_prediction ProductionProcessedVifPrediction.primaryRows wire

theorem normalized_primary (wire buffer : Slice U8) (strict : Bool) :
    Predicts ProductionProcessedVifPrediction.primaryRows (normalizedApplication wire buffer strict) :=
  normalized_prediction ProductionProcessedVifPrediction.primaryRows wire buffer strict

theorem accepted_format_a_primary (data buffer : Slice U8)
    (format : FormatAFrame) (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      Predicts ProductionProcessedVifPrediction.primaryRows (crcFree wire) ∧ ∀ strict,
        Predicts ProductionProcessedVifPrediction.primaryRows (normalizedApplication data buffer strict) :=
  accepted_format_a_prediction ProductionProcessedVifPrediction.primaryRows data buffer format integrity capacity

#print axioms raw_primary
#print axioms crc_free_primary
#print axioms normalized_primary
#print axioms accepted_format_a_primary
#print axioms raw_prediction
#print axioms crc_free_prediction
#print axioms normalized_prediction
#print axioms accepted_format_a_prediction
#print axioms raw
#print axioms crc_free
#print axioms normalized
#print axioms accepted_format_a

end ProductionWirelessRecordRecovery
