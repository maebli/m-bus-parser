import Mode2FramePayloadProof
import RootSpecialDifRecordProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.mbus_data ParserProof
open Mode2FramePayload (mode2 body)
open SpecialDifRecord (Code Metadata)

namespace SpecialDifFrame

def firstStep (code : Code) (tail : List U8) (metadata : Metadata code) (records : DataRecords) : Prop :=
  next_record records.data records.long_tpl_header records.offset ⦃ fun (result, next) =>
    (∃ record, result = some record ∧ SpecialDifRecord.agrees code metadata tail record) ∧
    next.val = (if code.readsRest then tail.length + 1 else 1) ∧
    records.data.val.drop next.val = (if code.readsRest then [] else tail) ⦄

private theorem step (data : Slice U8) (code : Code) (tail : List U8) (metadata : Metadata code)
    (wire : data.val = code.byte :: tail) :
    firstStep code tail metadata ⟨0#usize, data, none⟩ := by
  simpa [firstStep, wire] using SpecialDifRecord.step code data none 0#usize tail (by simpa using wire) metadata

theorem wired (data input : Slice U8) (frame : WiredFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (code : Code) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input)
    (wire : input.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status (code.byte :: tail))
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : Metadata code) :
    (parseWired data ⦃ Mode2FramePayload.agrees frame (code.byte :: tail) (fun _ => firstStep code tail metadata) ⦄) ∧
    (parseStrictWired data ⦃ Mode2FramePayload.agrees frame (code.byte :: tail) (fun _ => firstStep code tail metadata) ⦄) :=
  Mode2FramePayload.wired data input frame id0 id1 id2 id3 m0 m1 version device access status _ admitted hasPayload
    wire number valid _ (fun _ bytes _ payload => step bytes code tail metadata payload)

theorem wireless (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (code : Code) (tail : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status
      (code.byte :: tail))
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : Metadata code) :
    (parseWireless data ⦃ Mode2FramePayload.agrees frame (code.byte :: tail) (fun _ => firstStep code tail metadata) ⦄) ∧
    (parseStrictWireless data ⦃ Mode2FramePayload.agrees frame (code.byte :: tail)
      (fun _ => firstStep code tail metadata) ⦄) :=
  Mode2FramePayload.wireless data frame id0 id1 id2 id3 m0 m1 version device access status _ admitted wire
    number valid _ (fun _ bytes _ payload => step bytes code tail metadata payload)

def shortAgrees (frame : F) (code : Code) (tail : List U8) (metadata : Metadata code)
    (outcome : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ packet header records, outcome = .Ok packet ∧ packet.frame = frame ∧ packet.application_error = none ∧
    packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header records.data) ∧
    packet.data_records = some records ∧ records.offset = 0#usize ∧ records.long_tpl_header = none ∧
    records.data.val = code.byte :: tail ∧ firstStep code tail metadata records

private theorem short_step (frame : F) (ci access status : U8) (code : Code) (tail : List U8)
    (metadata : Metadata code) (truncated : core.result.Result (MbusData F) MbusError → Prop)
    (outcome : core.result.Result (MbusData F) MbusError)
    (parsed : shortTransportFrameAgrees (· = frame) ci
      (access :: status :: 0#u8 :: 0#u8 :: code.byte :: tail) truncated outcome) :
    shortAgrees frame code tail metadata outcome := by
  obtain ⟨_, header, payload, rfl, _, wire, rfl⟩ := parsed
  exact ⟨_, header, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, wire, step payload code tail metadata wire⟩

theorem wired_short (data payload : Slice U8) (frame : WiredFrame) (ci access status : U8)
    (code : Code) (tail : List U8) (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci :: access :: status :: 0#u8 :: 0#u8 :: code.byte :: tail)
    (valid : ShortTransportEntryProof.supported ci) (direct : ci ≠ 0xA0#u8) (metadata : Metadata code) :
    (parseWired data ⦃ shortAgrees frame code tail metadata ⦄) ∧
    (parseStrictWired data ⦃ shortAgrees frame code tail metadata ⦄) :=
  ⟨spec_mono (wired_compatible_short_transport_correct data payload frame ci _ admitted hasPayload wire valid)
      (by simpa only [direct, ite_false] using short_step frame ci access status code tail metadata _),
    spec_mono (wired_strict_short_transport_correct data payload frame ci _ admitted hasPayload wire valid)
      (by simpa only [direct, ite_false] using short_step frame ci access status code tail metadata _)⟩

theorem wireless_short (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame) (ci access status : U8)
    (code : Code) (tail : List U8) (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci :: access :: status :: 0#u8 :: 0#u8 :: code.byte :: tail)
    (valid : ShortTransportEntryProof.supported ci) (direct : ci ≠ 0xA0#u8) (metadata : Metadata code) :
    (parseWireless data ⦃ shortAgrees frame code tail metadata ⦄) ∧
    (parseStrictWireless data ⦃ shortAgrees frame code tail metadata ⦄) :=
  ⟨spec_mono (wireless_compatible_short_transport_correct data frame ci _ admitted wire valid)
      (by simpa only [direct, ite_false] using short_step frame ci access status code tail metadata _),
    spec_mono (wireless_strict_short_transport_correct data frame ci _ admitted wire valid)
      (by simpa only [direct, ite_false] using short_step frame ci access status code tail metadata _)⟩

#print axioms wired
#print axioms wireless
#print axioms wired_short
#print axioms wireless_short

end SpecialDifFrame
