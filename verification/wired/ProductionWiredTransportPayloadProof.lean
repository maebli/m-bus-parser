import ProductionWiredPayloadProof
import WiredLongApplicationProof
import WiredTransportPayloadProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_application_layer ProductionWiredRoot ProductionTransportPayload

namespace ProductionWiredTransportPayload

private theorem returned {specification : Application → Prop} (input : Result Application)
    (checked : input ⦃ specification ⦄) :
    ∃ result, input = ok result ∧ specification result := by
  generalize actual : input = value at checked ⊢
  cases value with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret result => exact ⟨result, rfl, (spec_ok _).mp checked⟩

theorem short_with_configuration (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload) :
    ∃ frame packet header bytes, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, false⟩ := by
  obtain ⟨frame, input, physical, _, wireBytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address (ci :: tail) link
  obtain ⟨application, checked, agrees⟩ :=
    returned _ (ProductionShortIterator.public_correct input strict ci tail supported wireBytes)
  rw [wireBytes, headerBytes] at agrees
  obtain ⟨header, bytes, result, config, exactBytes⟩ := short_complete ci access status low high payload agrees
  have exactApplication : ProductionApplicationEntry.outcome input strict =
      ok (.Ok (.VariableDataStructureWithShortTplHeader none none header bytes)) := by
    rw [← ProductionPublicDispatch.exact, checked, result]
  let block := UserDataBlock.VariableDataStructureWithShortTplHeader none none header bytes
  let packet : Packet := ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩
  refine ⟨frame, packet, header, bytes, physical, ?_, rfl, rfl, config, exactBytes, ?_⟩
  · rw [ran, exactApplication, bind_ok]
    rfl
  · change (if RootRecordSelection.encrypted header.configuration_field then none
         else some (⟨0#usize, bytes, false⟩ : DataRecords)) = _
    rw [wire_encryption header.configuration_field low high config]

theorem short_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload) :
    ∃ frame packet header bytes, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, false⟩ := by
  obtain ⟨frame, packet, header, bytes, physical, parsed, actualFrame, block, _, content, records⟩ :=
    short_with_configuration wire strict control ci function address access status low high tail payload link supported headerBytes
  exact ⟨frame, packet, header, bytes, physical, parsed, actualFrame, block, content, records⟩

theorem long_with_configuration (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification) :
    ∃ frame packet header bytes,
      ProductionWired.carries control function address
        (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload)
        (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      ProductionManufacturerCode.agrees (WireManufacturerOrder.word m0 m1 order) header.manufacturer ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, order⟩ := by
  obtain ⟨frame, input, physical, _, wireBytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  obtain ⟨application, checked, agrees⟩ :=
    returned _ (ProductionLongApplication.public_correct input strict ci route order supported _ wireBytes)
  simp [ProductionLongApplication.agrees, identity] at agrees
  obtain ⟨header, bytes, result, _, manufacturer, _, _, orderEq, _, _, _, config, exactBytes⟩ := agrees
  have exactApplication : ProductionApplicationEntry.outcome input strict =
      ok (.Ok (.VariableDataStructureWithLongTplHeader none none header bytes)) := by
    rw [← ProductionPublicDispatch.exact, checked, result]
  let block := UserDataBlock.VariableDataStructureWithLongTplHeader none none header bytes
  let packet : Packet := ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩
  refine ⟨frame, packet, header, bytes, physical, ?_, rfl, rfl, manufacturer, config, exactBytes, ?_⟩
  · rw [ran, exactApplication, bind_ok]
    rfl
  · change (if RootRecordSelection.encrypted header.short_tpl_header.configuration_field then none
          else some (⟨0#usize, bytes, header.lsb_order⟩ : DataRecords)) = _
    rw [wire_encryption header.short_tpl_header.configuration_field low high config, orderEq]

theorem long_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification) :
    ∃ frame packet header bytes,
      ProductionWired.carries control function address
        (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload)
        (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      bytes.val = payload ∧ packet.data_records =
        if wireEncrypted low high then none else some ⟨0#usize, bytes, order⟩ := by
  obtain ⟨frame, packet, header, bytes, physical, parsed, actualFrame, block, _, _, content, records⟩ :=
    long_with_configuration wire strict control ci function address route order a b c d m0 m1 version device access status low high payload link supported identity
  exact ⟨frame, packet, header, bytes, physical, parsed, actualFrame, block, content, records⟩

#print axioms short_from_wire
#print axioms long_from_wire

end ProductionWiredTransportPayload
