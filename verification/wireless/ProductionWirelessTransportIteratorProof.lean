import ProductionWirelessRecordIteratorProof
import ProductionWirelessTransportResultProof
import ProductionTransportPayloadProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_application_layer
open ProductionWirelessDispatch ProductionWirelessTransportResult ProductionRecordIterator
open ProductionTransportPayload

namespace ProductionWirelessTransportIterator

theorem short_payload (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci access status low high : U8)
    (tail payload : List U8) (outer : frame.data.val = ci :: tail)
    (supported : ProductionShortApplication.ShortCI ci)
    (body : frame.data.val.drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload) :
    ∃ packet header bytes, read strict = ok (.Ok packet) ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, false⟩ := by
  obtain ⟨app, appEq, output⟩ := (handled strict ci tail outer).1 supported
  rw [body] at appEq
  obtain ⟨header, bytes, result, raw, exactBytes⟩ := short_complete ci access status low high payload appEq
  subst app
  let block := UserDataBlock.VariableDataStructureWithShortTplHeader none none header bytes
  refine ⟨packetOf frame (.Ok block), header, bytes, ?_, rfl, exactBytes, ?_⟩
  · cases strict <;> simpa [packetResult, packetOf, require, block] using output
  · rw [short_records, wire_encryption header.configuration_field low high raw]

theorem long_payload (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci : U8) (control : ControlInformation)
    (order : Bool) (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (wire : frame.data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: payload)
    (supported : ProductionLongApplication.Route ci control order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification) :
    ∃ packet header bytes, read strict = ok (.Ok packet) ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, order⟩ := by
  obtain ⟨app, appEq, output⟩ := (handled strict ci _ wire).2 control order supported
  simp [ProductionLongApplication.agrees, identity] at appEq
  obtain ⟨header, bytes, result, _, _, _, _, orderEq, _, _, _, raw, exactBytes⟩ := appEq
  subst app
  let block := UserDataBlock.VariableDataStructureWithLongTplHeader none none header bytes
  refine ⟨packetOf frame (.Ok block), header, bytes, ?_, rfl, exactBytes, ?_⟩
  · cases strict <;> simpa [packetResult, packetOf, require, block] using output
  · rw [long_records, wire_encryption header.short_tpl_header.configuration_field low high raw, orderEq]

theorem short_skipped (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci access status low high : U8)
    (tail payload : List U8) (outer : frame.data.val = ci :: tail)
    (supported : ProductionShortApplication.ShortCI ci)
    (body : frame.data.val.drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload)
    (mode : high.val % 32 = 0) (padding : ∀ byte ∈ payload, Skipped byte) :
    ∃ packet records, read strict = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = payload ∧ records.offset = 0#usize ∧ records.msb_first = false ∧
      next records = ok (none, {records with offset := records.data.len}) := by
  obtain ⟨packet, _, bytes, output, _, exactBytes, selected⟩ :=
    short_payload frame read handled strict ci access status low high tail payload outer supported body
  refine ⟨packet, ⟨0#usize, bytes, false⟩, output, ?_, exactBytes, rfl, rfl, ?_⟩
  · simpa [wireEncrypted, mode] using selected
  · apply skip_to_end _ (by simp)
    simpa [exactBytes] using padding

theorem long_skipped (frame : WirelessFrame) (read : Bool → Result (core.result.Result Packet MbusError))
    (handled : HandlesTransport read frame) (strict : Bool) (ci : U8) (control : ControlInformation)
    (order : Bool) (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (wire : frame.data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: payload)
    (supported : ProductionLongApplication.Route ci control order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification)
    (mode : high.val % 32 = 0) (padding : ∀ byte ∈ payload, Skipped byte) :
    ∃ packet records, read strict = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.data.val = payload ∧ records.offset = 0#usize ∧ records.msb_first = order ∧
      next records = ok (none, {records with offset := records.data.len}) := by
  obtain ⟨packet, _, bytes, output, _, exactBytes, selected⟩ :=
    long_payload frame read handled strict ci control order a b c d m0 m1 version device access status low high
      payload wire supported identity
  refine ⟨packet, ⟨0#usize, bytes, order⟩, output, ?_, exactBytes, rfl, rfl, ?_⟩
  · simpa [wireEncrypted, mode] using selected
  · apply skip_to_end _ (by simp)
    simpa [exactBytes] using padding

#print axioms short_payload
#print axioms long_payload
#print axioms short_skipped
#print axioms long_skipped

end ProductionWirelessTransportIterator
