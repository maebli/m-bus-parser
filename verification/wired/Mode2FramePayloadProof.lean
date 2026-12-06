import ParserProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.mbus_data ParserProof

namespace Mode2FramePayload

abbrev mode2 : OmsLongTransport.LegacyControl := .response true

def body (id0 id1 id2 id3 m0 m1 version device access status : U8) (payload : List U8) : List U8 :=
  [id0, id1, id2, id3, m0, m1, version, device, access, status, 0#u8, 0#u8] ++ payload

def agrees (frame : F) (payload : List U8)
    (post : LongTplHeader → DataRecords → Prop)
    (outcome : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ packet header records, outcome = .Ok packet ∧ packet.frame = frame ∧ packet.application_error = none ∧
    packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header records.data) ∧
    header.lsb_order = true ∧ packet.data_records = some records ∧
    records.offset = 0#usize ∧ records.long_tpl_header = none ∧ records.data.val = payload ∧ post header records

private theorem compose (frame : F) (id0 id1 id2 id3 m0 m1 version device access status : U8)
    (payload : List U8) (post : LongTplHeader → DataRecords → Prop)
    (establish : ∀ header data, header.lsb_order = true → data.val = payload →
      post header ⟨0#usize, data, none⟩)
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (block : ApplicationResult) (parsed :
      longApplicationAgrees mode2 (body id0 id1 id2 id3 m0 m1 version device access status payload) block) :
    agrees frame payload post (.Ok (assemble frame (some block))) ∧
    agrees frame payload post (assembleStrict frame block) := by
  simp only [body, List.cons_append, List.nil_append, longApplicationAgrees, valid] at parsed
  obtain ⟨header, data, fields, wire, rfl⟩ := parsed
  obtain ⟨_, _, _, _, _, _, _, _, order⟩ := fields
  have accepted : agrees frame payload post
      (.Ok (assemble frame (some (.Ok (.VariableDataStructureWithLongTplHeader none none header data))))) :=
    ⟨_, header, ⟨0#usize, data, none⟩, rfl, rfl, rfl, rfl, order, rfl, rfl, rfl, wire, establish header data order wire⟩
  exact ⟨accepted, accepted⟩

theorem wired (data input : Slice U8) (frame : WiredFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (payload : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input)
    (wire : input.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status payload)
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (post : LongTplHeader → DataRecords → Prop)
    (establish : ∀ header data, header.lsb_order = true → data.val = payload →
      post header ⟨0#usize, data, none⟩) :
    (parseWired data ⦃ agrees frame payload post ⦄) ∧
    (parseStrictWired data ⦃ agrees frame payload post ⦄) := by
  obtain ⟨compatible, strict⟩ := wired_long_transport_correct data input frame mode2 _ admitted hasPayload wire
  constructor
  · apply spec_mono compatible
    rintro _ ⟨block, parsed, rfl⟩
    exact (compose frame id0 id1 id2 id3 m0 m1 version device access status payload post establish number valid block parsed).1
  · apply spec_mono strict
    rintro _ ⟨block, parsed, rfl⟩
    exact (compose frame id0 id1 id2 id3 m0 m1 version device access status payload post establish number valid block parsed).2

theorem wireless (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (id0 id1 id2 id3 m0 m1 version device access status : U8) (payload : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = mode2.byte :: body id0 id1 id2 id3 m0 m1 version device access status payload)
    (number : Nat) (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes mode2 id0 id1 id2 id3).val.reverse = .ok number)
    (post : LongTplHeader → DataRecords → Prop)
    (establish : ∀ header data, header.lsb_order = true → data.val = payload →
      post header ⟨0#usize, data, none⟩) :
    (parseWireless data ⦃ agrees frame payload post ⦄) ∧
    (parseStrictWireless data ⦃ agrees frame payload post ⦄) := by
  obtain ⟨compatible, strict⟩ := wireless_long_transport_correct data frame mode2 _ admitted wire
  constructor
  · apply spec_mono compatible
    rintro _ ⟨block, parsed, rfl⟩
    exact (compose frame id0 id1 id2 id3 m0 m1 version device access status payload post establish number valid block parsed).1
  · apply spec_mono strict
    rintro _ ⟨block, parsed, rfl⟩
    exact (compose frame id0 id1 id2 id3 m0 m1 version device access status payload post establish number valid block parsed).2

end Mode2FramePayload
