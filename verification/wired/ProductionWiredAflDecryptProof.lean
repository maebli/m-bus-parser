import ProductionWiredAflCiphertextProof
import AflWorkerDispatchOnWired

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot
open m_bus_parser.m_bus_core.authentication m_bus_parser.m_bus_core.decryption
open m_bus_parser.m_bus_core.decryption.mode7 m_bus_parser.m_bus_core.decryption.mode10

namespace ProductionWiredAflDecrypt

open ProductionAflWorkerDispatch

theorem short_from_wire {K : Type} (keys : KeyProvider K)
    (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci access status low high : U8) (rest content : List U8),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: rest →
        ProductionShortApplication.ShortCI ci →
        fields.transport.drop (ProductionShortApplication.headerStart ci).val = access :: status :: low :: high :: content →
        (high.val % 32 = 7 ∨ high.val % 32 = 10) →
        ∃ (header : ShortTplHeader) (bytes : Slice U8) (auth : AuthenticationHeader),
          header.configuration_field.raw.val = low.val + 256 * high.val ∧
          bytes.val = content ∧ AflHeaderProof.fields (.Ok auth) = .Ok fields ∧
          parse strict wire = ok (.Ok ⟨frame, some (.VariableDataStructureWithShortTplHeader none (some body) header bytes), none, none⟩) ∧
          ∀ (provider : K) (manufacturer : ManufacturerCode) (identification : U32)
            (version : U8) (device : DeviceType) (output : Slice U8),
            UserDataBlock.decrypt_variable_data_with_context keys
                (.VariableDataStructureWithShortTplHeader none (some body) header bytes)
                provider manufacturer identification version device output =
              decrypt keys header bytes auth provider manufacturer identification version device output := by
  obtain ⟨frame, body, _, hasBody, bodyBytes, parsed⟩ :=
    ProductionWiredAflCiphertext.short_from_wire wire strict control function address tail link
  refine ⟨frame, body, hasBody, bodyBytes, ?_⟩
  intro fields ci access status low high rest content accepts transport supported shape mode
  obtain ⟨header, bytes, configuration, ciphertext, packet⟩ :=
    parsed fields ci access status low high rest content accepts transport supported shape
  have allowed : ProductionAflLong.modeByteAllowed high := by
    rcases mode with mode | mode
    · exact Or.inl mode
    · exact Or.inr (Or.inl mode)
  obtain ⟨auth, accepted, headerFields⟩ :=
    ProductionAflNested.reparse_authentication body strict fields accepts
  exact ⟨header, bytes, auth, configuration, ciphertext, headerFields, by simpa [allowed] using packet,
    short keys header bytes body auth accepted (mode_of_wire low high configuration mode)⟩

theorem long_from_wire {K : Type} (keys : KeyProvider K)
    (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci a b c d m0 m1 version device access status low high : U8)
        (content : List U8) (information : ControlInformation) (reverse : Bool) (number : Nat),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: content →
        ProductionLongApplication.Route ci information reverse →
        MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number →
        (high.val % 32 = 7 ∨ high.val % 32 = 10) →
        ∃ (header : LongTplHeader) (bytes : Slice U8) (auth : AuthenticationHeader),
          header.identification_number.number.val = number ∧
          header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
          bytes.val = content ∧ AflHeaderProof.fields (.Ok auth) = .Ok fields ∧
          parse strict wire = ok (.Ok ⟨frame, some (.VariableDataStructureWithLongTplHeader none (some body) header bytes), none, none⟩) ∧
          ∀ (manufacturer : ManufacturerCode), header.manufacturer = .Ok manufacturer →
            ∀ (provider : K) (output : Slice U8),
              UserDataBlock.decrypt_variable_data keys
                (.VariableDataStructureWithLongTplHeader none (some body) header bytes) provider output =
                decrypt keys header.short_tpl_header bytes auth provider manufacturer
                  header.identification_number.number header.version header.device_type output := by
  obtain ⟨frame, body, _, hasBody, bodyBytes, parsed⟩ :=
    ProductionWiredAflCiphertext.long_from_wire wire strict control function address tail link
  refine ⟨frame, body, hasBody, bodyBytes, ?_⟩
  intro fields ci a b c d m0 m1 version device access status low high content information reverse number
    accepts transport supported identity mode
  obtain ⟨header, bytes, identification, configuration, ciphertext, packet⟩ :=
    parsed fields ci a b c d m0 m1 version device access status low high content information reverse number
      accepts transport supported identity
  have allowed : ProductionAflLong.modeByteAllowed high := by
    rcases mode with mode | mode
    · exact Or.inl mode
    · exact Or.inr (Or.inl mode)
  obtain ⟨auth, accepted, headerFields⟩ :=
    ProductionAflNested.reparse_authentication body strict fields accepts
  exact ⟨header, bytes, auth, identification, configuration, ciphertext, headerFields,
    by simpa [allowed] using packet,
    long keys header bytes body auth accepted (mode_of_wire low high configuration mode)⟩

#print axioms short_from_wire
#print axioms long_from_wire

end ProductionWiredAflDecrypt
