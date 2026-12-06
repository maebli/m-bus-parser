import ParserProof
import RootDataFieldProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.mbus_data ParserProof

namespace ShortTransportRecords

def iteratorEndsAt (frame : F) (ci access status : U8) (bytes : List U8)
    (result : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ packet iterator header, result = .Ok packet ∧ packet.frame = frame ∧ packet.application_error = none ∧
    OmsShortTransport.agrees ci (access :: status :: 0#u8 :: 0#u8 :: bytes) (.Ok header) ∧
    packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header iterator.data) ∧
    packet.data_records = some iterator ∧ iterator.offset = 0#usize ∧
    iterator.data.val = bytes ∧ iterator.long_tpl_header = none ∧
    ∀ next, next_record iterator.data iterator.long_tpl_header iterator.offset = ok (none, next) ↔
      next.val = bytes.length ∧ ∀ byte ∈ bytes, DataField.skippedDif byte

private theorem compose (frame : F) (bytes : List U8) (ci access status : U8)
    (truncated : core.result.Result (MbusData F) MbusError → Prop)
    (result : core.result.Result (MbusData F) MbusError)
    (parsed : shortTransportFrameAgrees (· = frame) ci
      (access :: status :: 0#u8 :: 0#u8 :: bytes) truncated result) :
    iteratorEndsAt frame ci access status bytes result := by
  obtain ⟨_, header, payload, rfl, fields, wire, rfl⟩ := parsed
  refine ⟨_, _, header, rfl, rfl, rfl, fields, rfl, rfl, rfl, wire, rfl, ?_⟩
  intro next
  simpa [wire] using DataField.returns_none_iff payload none 0#usize next

theorem wired (data payload : Slice U8) (frame : WiredFrame) (ci access status : U8) (bytes : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci :: access :: status :: 0#u8 :: 0#u8 :: bytes)
    (valid : ShortTransportEntryProof.supported ci) (direct : ci ≠ 0xA0#u8) :
    (parseWired data ⦃ iteratorEndsAt frame ci access status bytes ⦄) ∧
    (parseStrictWired data ⦃ iteratorEndsAt frame ci access status bytes ⦄) := by
  exact ⟨spec_mono (wired_compatible_short_transport_correct data payload frame ci _ accepted hasPayload wire valid)
      (by simpa only [direct, ite_false] using compose frame bytes ci access status _),
    spec_mono (wired_strict_short_transport_correct data payload frame ci _ accepted hasPayload wire valid)
      (by simpa only [direct, ite_false] using compose frame bytes ci access status _)⟩

theorem wireless (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci access status : U8) (bytes : List U8) (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci :: access :: status :: 0#u8 :: 0#u8 :: bytes)
    (valid : ShortTransportEntryProof.supported ci) (direct : ci ≠ 0xA0#u8) :
    (parseWireless data ⦃ iteratorEndsAt frame ci access status bytes ⦄) ∧
    (parseStrictWireless data ⦃ iteratorEndsAt frame ci access status bytes ⦄) := by
  exact ⟨spec_mono (wireless_compatible_short_transport_correct data frame ci _ accepted wire valid)
      (by simpa only [direct, ite_false] using compose frame bytes ci access status _),
    spec_mono (wireless_strict_short_transport_correct data frame ci _ accepted wire valid)
      (by simpa only [direct, ite_false] using compose frame bytes ci access status _)⟩

#print axioms wired
#print axioms wireless

end ShortTransportRecords
