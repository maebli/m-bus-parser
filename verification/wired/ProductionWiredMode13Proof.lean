import ProductionWiredAflCiphertextProof
import ProductionWiredTransportPayloadProof
import WiredProductionMode13PublicChainProof

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot m_bus_core.decryption.mode13

namespace ProductionWiredMode13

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

def selected (header : ShortTplHeader) (data : Slice U8) :
    core.result.Result (Option Mode13Payload) Mode13Error :=
  match ProductionMode13Access.coreOutcome header.configuration_field data with
  | .Err error => .Err error
  | .Ok payload =>
    if payload.channel_request && header.control_information != 95#u8 then .Err .InvalidConfiguration
    else .Ok (some payload)

abbrev AesContract (aes : TlsPrimitive.AesGcmOpen) : Prop :=
  ∀ session nonce aad tag dest,
    proof_open_aes_gcm session nonce aad tag dest = aes session nonce.val aad.val tag.val dest.val

private theorem mode_of_wire (field : ConfigurationField) (low high : U8)
    (configuration : field.raw.val = low.val + 256 * high.val) (mode : high.val % 32 = 13) :
    ProductionMode13Access.isMode13 field := by
  have bound : low.val < 256 := by scalar_tac
  have highByte : field.raw.val / 256 = high.val := by omega
  simpa only [ProductionMode13Access.isMode13, highByte] using mode

theorem short_packet (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (packet : Packet) (header : ShortTplHeader) (body : Slice U8) (auth : Option (Slice U8))
    (block : packet.user_data = some (.VariableDataStructureWithShortTplHeader none auth header body))
    (mode : ProductionMode13Access.isMode13 header.configuration_field)
    (session : TlsSession) (output : Slice U8) :
    decryptPacket packet session output = staged aes (selected header body) session output := by
  simp only [decryptPacket, block]
  rw [ProductionMode13PublicChain.exact aes contract]
  simp [staged, selected, ProductionMode13Access.publicOutcome, ProductionMode13Access.transport, mode]
  rfl

theorem long_packet (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (packet : Packet) (header : LongTplHeader) (body : Slice U8) (auth : Option (Slice U8))
    (block : packet.user_data = some (.VariableDataStructureWithLongTplHeader none auth header body))
    (mode : ProductionMode13Access.isMode13 header.short_tpl_header.configuration_field)
    (session : TlsSession) (output : Slice U8) :
    decryptPacket packet session output = staged aes (selected header.short_tpl_header body) session output := by
  simp only [decryptPacket, block]
  rw [ProductionMode13PublicChain.exact aes contract]
  simp [staged, selected, ProductionMode13Access.publicOutcome, ProductionMode13Access.transport, mode]
  rfl

theorem direct_short_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail content : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: content)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : ShortTplHeader) (body : Slice U8),
      parse strict wire = ok (.Ok packet) ∧ body.val = content ∧
      ∀ session output, decryptPacket packet session output = staged aes (selected header body) session output := by
  obtain ⟨_, packet, header, body, _, parsed, _, block, raw, bytes, _⟩ :=
    ProductionWiredTransportPayload.short_with_configuration wire strict control ci function address
      access status low high tail content link supported headerBytes
  exact ⟨packet, header, body, parsed, bytes,
    short_packet aes contract packet header body none block (mode_of_wire _ low high raw mode)⟩

theorem nested_short_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control : U8) (function : m_bus_core.Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci access status low high : U8) (rest content : List U8),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: rest →
        ProductionShortApplication.ShortCI ci →
        fields.transport.drop (ProductionShortApplication.headerStart ci).val = access :: status :: low :: high :: content →
        high.val % 32 = 13 →
        ∃ (packet : Packet) (header : ShortTplHeader) (bytes : Slice U8),
          parse strict wire = ok (.Ok packet) ∧ bytes.val = content ∧
          ∀ session output, decryptPacket packet session output = staged aes (selected header bytes) session output := by
  obtain ⟨frame, body, _, hasBody, bodyBytes, parsed⟩ :=
    ProductionWiredAflCiphertext.short_from_wire wire strict control function address tail link
  refine ⟨frame, body, hasBody, bodyBytes, ?_⟩
  intro fields ci access status low high rest content accepts transport supported shape mode
  obtain ⟨header, bytes, raw, contentBytes, packet⟩ :=
    parsed fields ci access status low high rest content accepts transport supported shape
  have allowed : ProductionAflLong.modeByteAllowed high := Or.inr (Or.inr mode)
  let value : Packet := ⟨frame, some (.VariableDataStructureWithShortTplHeader none (some body) header bytes), none, none⟩
  exact ⟨value, header, bytes, by simpa [allowed, value] using packet, contentBytes,
    short_packet aes contract value header bytes (some body) rfl (mode_of_wire _ low high raw mode)⟩

theorem direct_long_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (content : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: content))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification)
    (mode : high.val % 32 = 13) :
    ∃ (packet : Packet) (header : LongTplHeader) (body : Slice U8),
      parse strict wire = ok (.Ok packet) ∧ body.val = content ∧
      ∀ session output, decryptPacket packet session output =
        staged aes (selected header.short_tpl_header body) session output := by
  obtain ⟨_, packet, header, body, _, parsed, _, block, _, raw, bytes, _⟩ :=
    ProductionWiredTransportPayload.long_with_configuration wire strict control ci function address route order
      a b c d m0 m1 version device access status low high content link supported identity
  exact ⟨packet, header, body, parsed, bytes,
    long_packet aes contract packet header body none block (mode_of_wire _ low high raw mode)⟩

theorem nested_long_from_wire (aes : TlsPrimitive.AesGcmOpen) (contract : AesContract aes)
    (wire : Slice U8) (strict : Bool) (control : U8) (function : m_bus_core.Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci a b c d m0 m1 version device access status low high : U8)
        (content : List U8) (information : ControlInformation) (reverse : Bool) (number : Nat),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: content →
        ProductionLongApplication.Route ci information reverse →
        MeterIdentification.decimalValue 0
          (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number →
        high.val % 32 = 13 →
        ∃ (packet : Packet) (header : LongTplHeader) (bytes : Slice U8),
          parse strict wire = ok (.Ok packet) ∧ bytes.val = content ∧
          ∀ session output, decryptPacket packet session output =
            staged aes (selected header.short_tpl_header bytes) session output := by
  obtain ⟨frame, body, _, hasBody, bodyBytes, parsed⟩ :=
    ProductionWiredAflCiphertext.long_from_wire wire strict control function address tail link
  refine ⟨frame, body, hasBody, bodyBytes, ?_⟩
  intro fields ci a b c d m0 m1 version device access status low high content information reverse number
    accepts transport supported identity mode
  obtain ⟨header, bytes, _, raw, contentBytes, packet⟩ :=
    parsed fields ci a b c d m0 m1 version device access status low high content information reverse number
      accepts transport supported identity
  have allowed : ProductionAflLong.modeByteAllowed high := Or.inr (Or.inr mode)
  let value : Packet := ⟨frame, some (.VariableDataStructureWithLongTplHeader none (some body) header bytes), none, none⟩
  exact ⟨value, header, bytes, by simpa [allowed, value] using packet, contentBytes,
    long_packet aes contract value header bytes (some body) rfl (mode_of_wire _ low high raw mode)⟩

#print axioms direct_long_from_wire
#print axioms nested_long_from_wire
#print axioms direct_short_from_wire
#print axioms nested_short_from_wire

end ProductionWiredMode13
