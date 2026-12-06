import Mode2FramePayloadProof
import RootUnsignedBcdRecordCoreProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.m_bus_application_layer.data_information
open m_bus_parser.mbus_data ParserProof
open Mode2FramePayload (mode2 body)

namespace Mode2UnsignedFrame

open FourDigitBcd (VolumeMetadata recordBytes recordAgrees)
open UnsignedBcd (pack)

theorem conversion_magnitudes (high low : Fin 100) :
    (FourDigitBcd.unsigned high low false).val = 100 * low.val + high.val ∧
    (FourDigitBcd.unsigned high low true).val = 100 * high.val + low.val :=
  ⟨rfl, rfl⟩

def recordAccepted (frame : F) (high low : Fin 100) (tail : List U8)
    (bare contextual : F64) : core.result.Result (MbusData F) MbusError → Prop :=
  Mode2FramePayload.agrees frame (recordBytes high low ++ tail) (fun header records =>
    (next_record records.data records.long_tpl_header records.offset ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ recordAgrees high low bare result) ∧
      next.val = 4 ∧ records.data.val.drop next.val = tail ⦄) ∧
    (next_record records.data (some header) records.offset ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ recordAgrees high low contextual result) ∧
      next.val = 4 ∧ records.data.val.drop next.val = tail ⦄))

private theorem step (data : Slice U8) (header : Option LongTplHeader) (high low : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes high low ++ tail)
    (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (FourDigitBcd.unsigned high low (FieldDecode.bcdLsbOrder header)) 1#i32 =
      ok value) :
    next_record data header 0#usize ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ recordAgrees high low value result) ∧
      next.val = 4 ∧ data.val.drop next.val = tail ⦄ := by
  simpa using FourDigitBcd.step_of_parse data header 0#usize (pack high) (pack low) tail (by simpa [recordBytes] using wire) _
    (FourDigitBcd.parsed_record (data.drop 0#usize) header high low tail (by simpa using wire) metadata value convert)

private theorem both_steps (header : LongTplHeader) (data : Slice U8) (high low : Fin 100)
    (tail : List U8) (ordered : header.lsb_order = true) (wire : data.val = recordBytes high low ++ tail)
    (metadata : VolumeMetadata) (bare contextual : F64)
    (convertBare : bcd_number_to_float (FourDigitBcd.unsigned high low false) 1#i32 = ok bare)
    (convertContext : bcd_number_to_float (FourDigitBcd.unsigned high low true) 1#i32 = ok contextual) :
    (next_record data none 0#usize ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ recordAgrees high low bare result) ∧
      next.val = 4 ∧ data.val.drop next.val = tail ⦄) ∧
    (next_record data (some header) 0#usize ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ recordAgrees high low contextual result) ∧
      next.val = 4 ∧ data.val.drop next.val = tail ⦄) :=
  ⟨step data none high low tail wire metadata bare convertBare,
   step data (some header) high low tail wire metadata contextual
     (by simpa [FieldDecode.bcdLsbOrder, ordered] using convertContext)⟩

theorem wired (data input : Slice U8) (frame : WiredFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (high low : Fin 100) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input)
    (wire : input.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status
      (recordBytes high low ++ tail))
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : VolumeMetadata) (bare contextual : F64)
    (convertBare : bcd_number_to_float (FourDigitBcd.unsigned high low false) 1#i32 = ok bare)
    (convertContext : bcd_number_to_float (FourDigitBcd.unsigned high low true) 1#i32 = ok contextual) :
    (parseWired data ⦃ recordAccepted frame high low tail bare contextual ⦄) ∧
    (parseStrictWired data ⦃ recordAccepted frame high low tail bare contextual ⦄) :=
  Mode2FramePayload.wired data input frame id0 id1 id2 id3 m0 m1 version device access status _ admitted hasPayload
    wire number valid _ (fun header bytes ordered payload =>
      both_steps header bytes high low tail ordered payload metadata bare contextual convertBare convertContext)

theorem wireless (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (high low : Fin 100) (tail : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status
      (recordBytes high low ++ tail))
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : VolumeMetadata) (bare contextual : F64)
    (convertBare : bcd_number_to_float (FourDigitBcd.unsigned high low false) 1#i32 = ok bare)
    (convertContext : bcd_number_to_float (FourDigitBcd.unsigned high low true) 1#i32 = ok contextual) :
    (parseWireless data ⦃ recordAccepted frame high low tail bare contextual ⦄) ∧
    (parseStrictWireless data ⦃ recordAccepted frame high low tail bare contextual ⦄) :=
  Mode2FramePayload.wireless data frame id0 id1 id2 id3 m0 m1 version device access status _ admitted wire
    number valid _ (fun header bytes ordered payload =>
      both_steps header bytes high low tail ordered payload metadata bare contextual convertBare convertContext)

#print axioms wired
#print axioms wireless

end Mode2UnsignedFrame
