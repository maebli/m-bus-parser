import ProductionWirelessTransportResultProof
import WirelessAflShortProof
import WirelessAflLongProof
import WirelessProductionMode13PublicChainProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data m_bus_application_layer m_bus_core
open m_bus_parser.wireless_mbus_link_layer m_bus_core.decryption.mode13
open ProductionWirelessWireApplication ProductionWirelessDispatch

namespace ProductionWirelessMode13

noncomputable def decryptPacket (packet : Packet) (session : TlsSession) (output : Slice U8) :
    Result ProductionMode13PublicChain.Outcome := do
  match packet.user_data with
  | none => ok (.Ok none, output)
  | some block =>
    let selected ← block.mode13_payload
    ProductionMode13PublicChain.finish (fun payload => payload.decrypt_into session output) selected output

def staged (aes : TlsPrimitive.AesGcmOpen) (selected : core.result.Result (Option Mode13Payload) Mode13Error)
    (session : TlsSession) (output : Slice U8) : Result ProductionMode13PublicChain.Outcome :=
  ProductionMode13PublicChain.finish
    (fun payload => ProductionTlsPreflight.expected
      (ProductionTlsDecryptComposition.afterPreflight
        (ProductionTlsDecryptComposition.aesGcmRecordCipher aes)) payload session output) selected output

abbrev AesContract (aes : TlsPrimitive.AesGcmOpen) : Prop :=
  ∀ session nonce aad tag dest,
    proof_open_aes_gcm session nonce aad tag dest = aes session nonce.val aad.val tag.val dest.val

def selected (header : ShortTplHeader) (data : Slice U8) :
    core.result.Result (Option Mode13Payload) Mode13Error :=
  match ProductionMode13Access.coreOutcome header.configuration_field data with
  | .Err error => .Err error
  | .Ok payload =>
    if payload.channel_request && header.control_information != 95#u8 then .Err .InvalidConfiguration
    else .Ok (some payload)

private theorem mode_of_wire (field : ConfigurationField) (low high : U8)
    (configuration : field.raw.val = low.val + 256 * high.val) (mode : high.val % 32 = 13) :
    ProductionMode13Access.isMode13 field := by
  have bound : low.val < 256 := by scalar_tac
  have highByte : field.raw.val / 256 = high.val := by omega
  simpa only [ProductionMode13Access.isMode13, highByte] using mode

theorem packet_run (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes) (packet : Packet)
    (block : UserDataBlock) (header : ShortTplHeader) (bytes : Slice U8)
    (found : packet.user_data = some block) (transport : ProductionMode13Access.transport block = some (header, bytes))
    (mode : ProductionMode13Access.isMode13 header.configuration_field)
    (session : TlsSession) (output : Slice U8) :
    decryptPacket packet session output = staged aes (selected header bytes) session output := by
  simp only [decryptPacket, found]
  rw [ProductionMode13PublicChain.exact aes contract]
  simp [staged, selected, ProductionMode13Access.publicOutcome, transport, mode]
  rfl

def Handoff (frame : WirelessFrame) (strict : Bool) (packet : Packet) : Prop :=
  outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict = ok (.Ok packet)

theorem short_after_link (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (frame : WirelessFrame) (strict : Bool) (ci access status low high : U8) (tail content : List U8)
    (wire : frame.data.val = ci :: tail) (supported : ProductionShortApplication.ShortCI ci)
    (body : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val = access :: status :: low :: high :: content)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : ShortTplHeader) (bytes : Slice U8), Handoff frame strict packet ∧
      header.control_information = ci ∧ header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = content ∧
      ∀ session output, decryptPacket packet session output = staged aes (selected header bytes) session output := by
  obtain ⟨decoded, agrees, run⟩ := ProductionWirelessTransportResult.short_after_link frame strict ci tail supported wire
  rw [wire, body] at agrees
  cases decoded with
  | Err error => simp [ProductionShortApplication.agrees] at agrees
  | Ok block =>
    cases block <;> simp [ProductionShortApplication.agrees] at agrees
    rename_i ell auth header bytes
    cases ell <;> cases auth <;> simp at agrees
    obtain ⟨ciEq, _, _, config, suffix⟩ := agrees
    let app := UserDataBlock.VariableDataStructureWithShortTplHeader none none header bytes
    let packet := packetOf frame (.Ok app)
    refine ⟨packet, header, bytes, ?_, ciEq, config, suffix, ?_⟩
    · cases strict <;> simpa [Handoff, ProductionWirelessTransportResult.packetResult, require, packet, app, packetOf] using run
    · exact packet_run aes contract packet app header bytes rfl rfl (mode_of_wire _ low high config mode)

theorem long_after_link (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (frame : WirelessFrame) (strict : Bool) (ci a b c d m0 m1 version device access status low high : U8)
    (content : List U8) (information : ControlInformation) (order : Bool)
    (wire : frame.data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: content)
    (supported : ProductionLongApplication.Route ci information order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse = .ok number)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : LongTplHeader) (bytes : Slice U8), Handoff frame strict packet ∧ header.short_tpl_header.control_information = ci ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = content ∧
      ∀ session output,
        decryptPacket packet session output = staged aes (selected header.short_tpl_header bytes) session output := by
  obtain ⟨decoded, agrees, run⟩ := ProductionWirelessTransportResult.long_after_link frame strict ci _ information order supported wire
  simp [ProductionLongApplication.agrees, identity] at agrees
  obtain ⟨header, bytes, result, _, _, _, _, _, ciEq, _, _, config, suffix⟩ := agrees
  let app := UserDataBlock.VariableDataStructureWithLongTplHeader none none header bytes
  let packet := packetOf frame (.Ok app)
  refine ⟨packet, header, bytes, ?_, ciEq, config, suffix, ?_⟩
  · rw [result] at run
    cases strict <;> simpa [Handoff, ProductionWirelessTransportResult.packetResult, require, packet, app, packetOf] using run
  · exact packet_run aes contract packet app header.short_tpl_header bytes rfl rfl (mode_of_wire _ low high config mode)

private theorem afl_packet (frame : WirelessFrame) (strict : Bool) (app : UserDataBlock)
    (outer : frame.data.val.head? = some 0x90#u8)
    (decoded : UserDataBlock.parse frame.data strict = ok (.Ok app)) :
    Handoff frame strict (packetOf frame (.Ok app)) := by
  have ordinary : ellOnly frame.control_field frame.data.val = none := by
    unfold ellOnly
    rw [← List.head?_eq_getElem?, outer]
    rfl
  have run := (ProductionPublicDispatch.exact frame.data strict).symm.trans decoded
  cases strict <;> simp [Handoff, outcomeWith, ProductionRootApplication.assembly, ordinary, run, require, packetOf]

theorem nested_short_after_link (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (frame : WirelessFrame) (strict : Bool)
    (outer : frame.data.val.head? = some 0x90#u8)
    (fields : AflHeaderProof.HeaderFields) (accepted : ProductionAflNested.header frame.data strict = .Ok fields)
    (ci access status low high : U8) (rest content : List U8)
    (transport : fields.transport = ci :: rest) (supported : ProductionShortApplication.ShortCI ci)
    (shape : fields.transport.drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: content)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : ShortTplHeader) (bytes : Slice U8), Handoff frame strict packet ∧
      header.control_information = ci ∧ header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = content ∧
      ∀ session output, decryptPacket packet session output = staged aes (selected header bytes) session output := by
  let cfg := core.num.U16.from_le_bytes (Array.make 2#usize [low, high])
  let header : ShortTplHeader := ⟨ci, access, status, ⟨cfg⟩⟩
  let bytes := ProductionAflNested.transportSlice content
  let app := UserDataBlock.VariableDataStructureWithShortTplHeader none (some frame.data) header bytes
  let packet := packetOf frame (.Ok app)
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
  have allowed : ProductionAflLong.modeByteAllowed high := Or.inr (Or.inr mode)
  have valid := (ProductionAflLong.mode_byte header low high config).2 allowed
  simp only [ProductionAflShort.expected, inner, shape] at observed
  change (if strict then parse_application_layer_strict_afl frame.data else parse_application_layer frame.data) =
    ok (ProductionAflFinish.attach frame.data (.VariableDataStructureWithShortTplHeader none none header bytes)) at observed
  have decoded : UserDataBlock.parse frame.data strict = ok (.Ok app) := by
    have acceptedPacket : (if strict then parse_application_layer_strict_afl frame.data else
        parse_application_layer frame.data) = ok (.Ok app) := by
      simpa only [ProductionAflFinish.attach, valid, ↓reduceIte, app] using observed
    cases strict <;> exact acceptedPacket
  exact ⟨packet, header, bytes, afl_packet frame strict app outer decoded, rfl, config, exactBytes,
    packet_run aes contract packet app header bytes rfl rfl (mode_of_wire _ low high config mode)⟩

theorem nested_long_after_link (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (frame : WirelessFrame) (strict : Bool)
    (outer : frame.data.val.head? = some 0x90#u8)
    (fields : AflHeaderProof.HeaderFields) (accepted : ProductionAflNested.header frame.data strict = .Ok fields)
    (ci a b c d m0 m1 version device access status low high : U8) (content : List U8)
    (transport : fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: content)
    (information : ControlInformation) (order : Bool) (supported : ProductionLongApplication.Route ci information order)
    (number : Nat) (identity : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d order).val.reverse = .ok number)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : LongTplHeader) (bytes : Slice U8), Handoff frame strict packet ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = content ∧
      ∀ session output,
        decryptPacket packet session output = staged aes (selected header.short_tpl_header bytes) session output := by
  obtain ⟨header, bytes, _, _, _, _, _, _, _, _, config, suffix, parsed⟩ :=
    ProductionAflLong.retained_payload frame.data strict outer fields accepted
      ci a b c d m0 m1 version device access status low high content transport information order supported number identity
  have admitted : ProductionAflLong.modeByteAllowed high := Or.inr (Or.inr mode)
  let app := UserDataBlock.VariableDataStructureWithLongTplHeader none (some frame.data) header bytes
  let packet := packetOf frame (.Ok app)
  have decoded : UserDataBlock.parse frame.data strict = ok (.Ok app) := by
    have acceptedPacket : (if strict then parse_application_layer_strict_afl frame.data else
        parse_application_layer frame.data) = ok (.Ok app) := by
      simpa [admitted, app] using parsed
    cases strict <;> exact acceptedPacket
  exact ⟨packet, header, bytes, afl_packet frame strict app outer decoded, config, suffix,
    packet_run aes contract packet app header.short_tpl_header bytes rfl rfl (mode_of_wire _ low high config mode)⟩

#print axioms nested_short_after_link
#print axioms nested_long_after_link

theorem raw_from_wire (wire : Slice U8) (strict : Bool) (frame : WirelessFrame) (packet : Packet)
    (link : ProductionWireless.frameOutcome wire true (.Ok frame)) (decoded : Handoff frame strict packet) :
    (if strict then ProductionWirelessDispatch.strict wire else legacy wire) = ok (.Ok packet) := by
  obtain ⟨actual, agrees, compatible, checked⟩ := ProductionWirelessWireApplication.public_raw wire
  have same := ProductionWireless.frameOutcome_unique wire true actual (.Ok frame) agrees link
  subst actual
  cases strict
  · exact compatible.trans decoded
  · exact checked.trans decoded

theorem crc_free_from_wire (wire : Slice U8) (frame : WirelessFrame) (packet : Packet)
    (link : ProductionWireless.frameOutcome wire false (.Ok frame)) (decoded : Handoff frame false packet) :
    crcFree wire = ok (.Ok packet) := by
  obtain ⟨actual, agrees, parsed⟩ := ProductionRootApplication.from_wire wire false
    ProductionPublicDispatch.first_byte ProductionPublicDispatch.authentication_marker
    (by intro value; cases value <;> rfl) (by simp)
  have same := ProductionWireless.frameOutcome_unique wire false actual (.Ok frame) agrees link
  subst actual
  exact parsed.trans decoded

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) (strict : Bool) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame packet, decoded = .Ok frame → Handoff frame strict packet →
        normalizedApplication data buffer strict = ok (.Ok packet) := by
  obtain ⟨wire, written, decoded, bytes, agrees, _, exact⟩ := ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, agrees, ?_⟩
  intro frame packet accepted fromFrame
  subst decoded
  exact (exact strict).trans fromFrame

theorem strict_format_a (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame packet, decoded = .Ok frame → Handoff frame true packet →
        normalizedApplication data buffer true = ok (.Ok packet) := by
  obtain ⟨wire, written, decoded, bytes, writtenBytes, agrees, _, checked⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, writtenBytes, agrees, ?_⟩
  intro frame packet accepted fromFrame
  subst decoded
  exact (checked true).trans fromFrame

#print axioms strict_format_a

theorem physical (wire : Slice U8) (strict : Bool) (frame : WirelessFrame)
    (aes : TlsPrimitive.AesGcmOpen) (state : core.result.Result (Option Mode13Payload) Mode13Error)
    (derived : ∃ packet, Handoff frame strict packet ∧
      ∀ session output, decryptPacket packet session output = staged aes state session output) :
    ∃ packet,
      (ProductionWireless.frameOutcome wire true (.Ok frame) →
        (if strict then ProductionWirelessDispatch.strict wire else legacy wire) = ok (.Ok packet)) ∧
      (strict = false → ProductionWireless.frameOutcome wire false (.Ok frame) →
        crcFree wire = ok (.Ok packet)) ∧
      ∀ session output, decryptPacket packet session output = staged aes state session output := by
  obtain ⟨packet, afterLink, exactDecryption⟩ := derived
  refine ⟨packet, fun accepted => raw_from_wire wire strict frame packet accepted afterLink, ?_, exactDecryption⟩
  intro compatible accepted
  subst strict
  exact crc_free_from_wire wire frame packet accepted afterLink

#print axioms physical
#print axioms short_after_link
#print axioms long_after_link
#print axioms raw_from_wire
#print axioms crc_free_from_wire
#print axioms normalized_from_wire

end ProductionWirelessMode13
