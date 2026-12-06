import ProductionWirelessWireApplicationProof
import WirelessAflShortProof
import WirelessAflLongProof
import AflWorkerDispatchOnWireless

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data m_bus_application_layer m_bus_core
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_core.authentication
open m_bus_parser.m_bus_core.decryption
open ProductionWirelessWireApplication ProductionWirelessDispatch ProductionAflWorkerDispatch

namespace ProductionWirelessAflDecrypt

def Retained (frame : WirelessFrame) (strict : Bool) (block : UserDataBlock) : Prop :=
  frame.data.val.head? = some 0x90#u8 ∧
  ProductionAflNested.outcome frame.data strict = ok (.Ok block) ∧ selectedRecords block = none

def packet (frame : WirelessFrame) (block : UserDataBlock) : Packet :=
  ⟨frame, some block, none, none⟩

private theorem after_link (frame : WirelessFrame) (strict : Bool) (block : UserDataBlock)
    (retained : Retained frame strict block) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict = ok (.Ok (packet frame block)) := by
  obtain ⟨head, decoded, records⟩ := retained
  have noEll : ellOnly frame.control_field frame.data.val = none := by
    unfold ellOnly
    rw [← List.head?_eq_getElem?, head]
    rfl
  have parsed := ProductionAflNested.public_dispatch frame.data strict head
  have run : UserDataBlock.parse frame.data strict = ok (.Ok block) := by
    rw [decoded] at parsed
    cases strict <;> exact parsed
  rw [ProductionPublicDispatch.exact] at run
  cases strict <;> simp [outcomeWith, ProductionRootApplication.assembly, noEll, run, packetOf, records, packet, require]

theorem raw_from_wire (wire : Slice U8) (strict : Bool) (frame : WirelessFrame) (block : UserDataBlock)
    (link : ProductionWireless.frameOutcome wire true (.Ok frame)) (retained : Retained frame strict block) :
    (if strict then ProductionWirelessDispatch.strict wire else legacy wire) = ok (.Ok (packet frame block)) := by
  obtain ⟨decoded, agrees, compatible, checked⟩ := ProductionWirelessWireApplication.public_raw wire
  have same := ProductionWireless.frameOutcome_unique wire true decoded (.Ok frame) agrees link
  subst decoded
  cases strict
  · exact compatible.trans (after_link frame false block retained)
  · exact checked.trans (after_link frame true block retained)

theorem crc_free_from_wire (wire : Slice U8) (frame : WirelessFrame) (block : UserDataBlock)
    (link : ProductionWireless.frameOutcome wire false (.Ok frame)) (retained : Retained frame false block) :
    crcFree wire = ok (.Ok (packet frame block)) := by
  obtain ⟨decoded, agrees, parsed⟩ := ProductionRootApplication.from_wire wire false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  have same := ProductionWireless.frameOutcome_unique wire false decoded (.Ok frame) agrees link
  subst decoded
  exact parsed.trans (after_link frame false block retained)

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) (strict : Bool) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame block, decoded = .Ok frame → Retained frame strict block →
        normalizedApplication data buffer strict = ok (.Ok (packet frame block)) := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame block accepted retained
  subst decoded
  exact (exact strict).trans (after_link frame strict block retained)

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame) (strict : Bool)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame block, decoded = .Ok frame → Retained frame strict block →
        normalizedApplication data buffer strict = ok (.Ok (packet frame block)) := by
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, _, exact⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, agrees, ?_⟩
  intro frame block accepted retained
  subst decoded
  exact (exact strict).trans (after_link frame strict block retained)

def Mode (high : U8) : Prop := high.val % 32 = 7 ∨ high.val % 32 = 10

private theorem admitted (high : U8) (mode : Mode high) : ProductionAflLong.modeByteAllowed high := by
  rcases mode with mode | mode
  · exact Or.inl mode
  · exact Or.inr (Or.inl mode)

private theorem protected_header (header : ShortTplHeader) (low high : U8)
    (config : header.configuration_field.raw.val = low.val + 256 * high.val) (mode : Mode high) :
    RootRecordSelection.encrypted header.configuration_field = true := by
  have chosen := mode_of_wire low high config mode
  rcases chosen with h | h <;> simp [RootRecordSelection.encrypted, h]

theorem short_retained {K : Type} (keys : KeyProvider K) (frame : WirelessFrame) (strict : Bool)
    (outer : frame.data.val.head? = some 0x90#u8)
    (fields : AflHeaderProof.HeaderFields) (accepted : ProductionAflNested.header frame.data strict = .Ok fields)
    (ci access status low high : U8) (rest content : List U8)
    (transport : fields.transport = ci :: rest) (supported : ProductionShortApplication.ShortCI ci)
    (shape : fields.transport.drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: content)
    (mode : Mode high) :
    ∃ (header : ShortTplHeader) (bytes : Slice U8) (auth : AuthenticationHeader),
      header.control_information = ci ∧ header.access_number = access ∧ header.status = status ∧
      header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = content ∧ AflHeaderProof.fields (.Ok auth) = .Ok fields ∧
      let block := UserDataBlock.VariableDataStructureWithShortTplHeader none (some frame.data) header bytes
      Retained frame strict block ∧
      ∀ provider output,
        UserDataBlock.decrypt_variable_data_with_context keys block provider
          frame.manufacturer_id.manufacturer_code frame.manufacturer_id.identification_number.number
          frame.manufacturer_id.version frame.manufacturer_id.device_type output =
        decrypt keys header bytes auth provider frame.manufacturer_id.manufacturer_code
          frame.manufacturer_id.identification_number.number frame.manufacturer_id.version
          frame.manufacturer_id.device_type output := by
  let cfg := core.num.U16.from_le_bytes (Array.make 2#usize [low, high])
  let header : ShortTplHeader := ⟨ci, access, status, ⟨cfg⟩⟩
  let bytes := ProductionAflNested.transportSlice content
  have config : header.configuration_field.raw.val = low.val + 256 * high.val := by
    have packed := WireBytes.littleEndianWord low high
    change (ok cfg : Result U16) ⦃ value => value.val = low.val + 256 * high.val ⦄ at packed
    exact (spec_ok cfg).mp packed
  have inner := ProductionAflNested.accepted_transport_bytes frame.data strict fields accepted
  have present : content.length ≤ fields.transport.length := by
    have width := congrArg List.length shape
    simp only [List.length_drop, List.length_cons] at width
    omega
  have received : fields.transport.length ≤ Usize.max := by
    rw [← inner]
    exact (ProductionAflNested.transportSlice fields.transport).property
  have exactBytes : bytes.val = content := by
    simp [bytes, ProductionAflNested.transportSlice, List.take_of_length_le (present.trans received)]
  have observed := ProductionAflShort.public_outcome frame.data strict outer fields accepted ci rest transport supported
  rw [ProductionAflNested.public_dispatch frame.data strict outer] at observed
  simp only [ProductionAflShort.expected, inner, shape] at observed
  change ProductionAflNested.outcome frame.data strict = ok
    (ProductionAflFinish.attach frame.data (.VariableDataStructureWithShortTplHeader none none header bytes)) at observed
  have valid := (ProductionAflLong.mode_byte header low high config).2 (admitted high mode)
  have encrypted := protected_header header low high config mode
  obtain ⟨auth, parsed, authFields⟩ := ProductionAflNested.reparse_authentication frame.data strict fields accepted
  refine ⟨header, bytes, auth, rfl, rfl, rfl, config, exactBytes, authFields, ⟨outer, ?_, ?_⟩, ?_⟩
  · simpa only [ProductionAflFinish.attach, valid, ↓reduceIte] using observed
  · simp [RootRecordSelection.selectedRecords, RootRecordSelection.linkEncrypted, encrypted]
  · intro provider output
    exact short keys header bytes frame.data auth parsed (mode_of_wire low high config mode)
      provider frame.manufacturer_id.manufacturer_code frame.manufacturer_id.identification_number.number
      frame.manufacturer_id.version frame.manufacturer_id.device_type output

theorem long_retained {K : Type} (keys : KeyProvider K) (frame : WirelessFrame) (strict : Bool)
    (outer : frame.data.val.head? = some 0x90#u8)
    (fields : AflHeaderProof.HeaderFields) (accepted : ProductionAflNested.header frame.data strict = .Ok fields)
    (ci a b c d m0 m1 version device access status low high : U8) (content : List U8)
    (transport : fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: content)
    (control : ControlInformation) (reverse : Bool) (route : ProductionLongApplication.Route ci control reverse)
    (number : Nat) (identification : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number)
    (mode : Mode high) :
    ∃ (header : LongTplHeader) (bytes : Slice U8) (auth : AuthenticationHeader),
      header.identification_number.number.val = number ∧
      ProductionManufacturerCode.agrees (WireManufacturerOrder.word m0 m1 reverse) header.manufacturer ∧
      header.version = version ∧ DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = content ∧ AflHeaderProof.fields (.Ok auth) = .Ok fields ∧
      let block := UserDataBlock.VariableDataStructureWithLongTplHeader none (some frame.data) header bytes
      Retained frame strict block ∧
      (∀ manufacturer, header.manufacturer = .Ok manufacturer → ∀ provider output,
        UserDataBlock.decrypt_variable_data keys block provider output =
          decrypt keys header.short_tpl_header bytes auth provider manufacturer
            header.identification_number.number header.version header.device_type output) ∧
      (∀ error, header.manufacturer = .Err error → ∀ provider output,
        UserDataBlock.decrypt_variable_data keys block provider output =
          ok (.Err .DecryptionFailed, output)) ∧
      (∀ provider output, UserDataBlock.decrypt_variable_data_with_context keys block provider
        frame.manufacturer_id.manufacturer_code frame.manufacturer_id.identification_number.number
        frame.manufacturer_id.version frame.manufacturer_id.device_type output =
          UserDataBlock.decrypt_variable_data keys block provider output) := by
  obtain ⟨header, bytes, id, manufacturer, ver, typ, _, _, _, _, config, suffix, observed⟩ :=
    ProductionAflLong.retained_payload frame.data strict outer fields accepted
      ci a b c d m0 m1 version device access status low high content transport control reverse route number identification
  rw [ProductionAflNested.public_dispatch frame.data strict outer] at observed
  have encrypted := protected_header header.short_tpl_header low high config mode
  obtain ⟨auth, parsed, authFields⟩ := ProductionAflNested.reparse_authentication frame.data strict fields accepted
  refine ⟨header, bytes, auth, id, manufacturer, ver, typ, config, suffix, authFields, ⟨outer, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [admitted high mode] using observed
  · simp [RootRecordSelection.selectedRecords, encrypted]
  · intro manufacturer identified
    exact long keys header bytes frame.data auth parsed (mode_of_wire low high config mode) manufacturer identified

  · exact long_invalid_manufacturer keys header bytes frame.data (mode_of_wire low high config mode)
  · intro provider output
    exact long_ignores_supplied_identity keys header bytes frame.data provider
      frame.manufacturer_id.manufacturer_code frame.manufacturer_id.identification_number.number
      frame.manufacturer_id.version frame.manufacturer_id.device_type output

#print axioms short_retained
#print axioms long_retained
#print axioms raw_from_wire
#print axioms crc_free_from_wire
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessAflDecrypt
