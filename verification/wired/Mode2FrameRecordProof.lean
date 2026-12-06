import Mode2FramePayloadProof
import RootSignedBcdRecordCoreProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.mbus_data ParserProof

namespace Mode2FrameRecord

abbrev mode2 : OmsLongTransport.LegacyControl := Mode2FramePayload.mode2

def body (id0 id1 id2 id3 m0 m1 version device access status : U8)
    (digit : Fin 10) (pair : Fin 100) (tail : List U8) : List U8 :=
  Mode2FramePayload.body id0 id1 id2 id3 m0 m1 version device access status
    (SignedBcdRecord.recordBytes digit pair ++ tail)

def recordRejected (frame : F) (digit : Fin 10) (pair : Fin 100) (tail : List U8)
    : core.result.Result (MbusData F) MbusError → Prop :=
  Mode2FramePayload.agrees frame (SignedBcdRecord.recordBytes digit pair ++ tail) (fun _ records =>
    next_record records.data records.long_tpl_header records.offset ⦃ fun (record, next) =>
      record = some (.Err SignedBcdRecord.invalidSign) ∧
      next.val = 4 ∧ records.data.val.drop next.val = tail ⦄)

theorem wired (data input : Slice U8) (frame : WiredFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (digit : Fin 10) (pair : Fin 100) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input)
    (wire : input.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status digit pair tail)
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : FourDigitBcd.VolumeMetadata) :
    (parseWired data ⦃ recordRejected frame digit pair tail ⦄) ∧
    (parseStrictWired data ⦃ recordRejected frame digit pair tail ⦄) :=
  Mode2FramePayload.wired data input frame id0 id1 id2 id3 m0 m1 version device access status _ admitted hasPayload
    wire number valid _ (fun _ bytes _ payload => by
      simpa using SignedBcdRecord.step_without_header bytes 0#usize digit pair tail (by simpa using payload) metadata)

theorem wireless (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (digit : Fin 10) (pair : Fin 100) (tail : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status digit pair tail)
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (metadata : FourDigitBcd.VolumeMetadata) :
    (parseWireless data ⦃ recordRejected frame digit pair tail ⦄) ∧
    (parseStrictWireless data ⦃ recordRejected frame digit pair tail ⦄) :=
  Mode2FramePayload.wireless data frame id0 id1 id2 id3 m0 m1 version device access status _ admitted
    wire number valid _ (fun _ bytes _ payload => by
      simpa using SignedBcdRecord.step_without_header bytes 0#usize digit pair tail (by simpa using payload) metadata)

private def witnessSlice (bytes : List U8) (bounded : bytes.length ≤ U32.max) : Slice U8 :=
  Slice.from bytes (bounded.trans (by scalar_tac))

private def witnessTransport : Slice U8 :=
  witnessSlice (mode2.byte :: body 0x12#u8 0x34#u8 0x56#u8 0x78#u8
    0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 1 23 []) (by rw [U32.max_eq]; decide)

def witnessInput : Slice U8 :=
  witnessSlice ([0x68#u8, 19#u8, 19#u8, 0x68#u8, 8#u8, 1#u8] ++
    witnessTransport.val ++ [0xC4#u8, 0x16#u8]) (by rw [U32.max_eq]; decide)

def witnessFrame : WiredFrame :=
  .LongFrame (.RspUd false false) (WiredFrames.wireAddress 1#u8) witnessTransport

theorem wired_witness (metadata : FourDigitBcd.VolumeMetadata) :
    (parseWired witnessInput ⦃ recordRejected witnessFrame 1 23 [] ⦄) ∧
    (parseStrictWired witnessInput ⦃ recordRejected witnessFrame 1 23 [] ⦄) := by
  have admitted : (WiredFrames.predict witnessInput.val).agrees (.Ok witnessFrame) := by
    change WiredFrames.carries 8#u8 (.RspUd false false) (WiredFrames.wireAddress 1#u8)
      witnessTransport.val (.Ok witnessFrame)
    exact ⟨by decide, rfl, rfl, rfl⟩
  exact wired witnessInput witnessTransport witnessFrame 0x12#u8 0x34#u8 0x56#u8 0x78#u8
    0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 1 23 [] admitted rfl rfl 12345678 (by decide) metadata

def wirelessWitnessInput : Slice U8 :=
  witnessSlice ([26#u8, 0x44#u8, 0x93#u8, 0x15#u8, 0x78#u8, 0x56#u8, 0x34#u8,
    0x12#u8, 0x33#u8, 3#u8] ++ witnessTransport.val) (by rw [U32.max_eq]; decide)

def wirelessWitnessFrame : wireless_mbus_link_layer.WirelessFrame :=
  ⟨0x44#u8, some .SndNr, ⟨⟨Array.make 3#usize ['E', 'L', 'S']⟩, ⟨12345678#u32⟩,
    .GasMeter, 0x33#u8, true⟩, witnessTransport⟩

set_option maxRecDepth 10000 in
theorem wireless_witness (metadata : FourDigitBcd.VolumeMetadata) :
    (parseWireless wirelessWitnessInput ⦃ recordRejected wirelessWitnessFrame 1 23 [] ⦄) ∧
    (parseStrictWireless wirelessWitnessInput ⦃ recordRejected wirelessWitnessFrame 1 23 [] ⦄) := by
  apply wireless wirelessWitnessInput wirelessWitnessFrame 0x12#u8 0x34#u8 0x56#u8 0x78#u8
    0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 1 23 [] _ rfl 12345678 (by decide) metadata
  change WirelessAddress.agrees (wirelessWitnessInput.val.drop 2) (.Ok wirelessWitnessFrame.manufacturer_id) ∧ _
  constructor
  · constructor
    · decide
    constructor
    · change ∀ letter ∈ ([5, 12, 19] : List Nat), PackedManufacturer.letterField letter
      simp [PackedManufacturer.letterField]
    exact ⟨rfl, rfl, rfl, ⟨3#u8, rfl, rfl⟩, rfl⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    have noTrailingCrc : OmsFormatA.blockValid wirelessWitnessInput.val = false := by rfl
    have limit : OmsFormatA.payloadEnd wirelessWitnessInput.val = wirelessWitnessInput.val.length := by
      simp [OmsFormatA.payloadEnd, OmsFormatA.trailingCrcOffset, noTrailingCrc]
    rw [limit]
    rfl

#print axioms wireless_witness

#print axioms wired
#print axioms wireless
#print axioms wired_witness

end Mode2FrameRecord
