import ProductionWiredAflProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open mbus_data wired_mbus_link_layer ProductionWiredRoot

namespace ProductionWiredAflCiphertext

private theorem protected_mode (header : ShortTplHeader)
    (allowed : ProductionAflFinish.modeAllowed header) :
    RootRecordSelection.encrypted header.configuration_field = true := by
  unfold ProductionAflFinish.modeAllowed at allowed
  unfold RootRecordSelection.encrypted
  rcases allowed with mode | mode | mode <;> simp [mode]

theorem long_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci a b c d m0 m1 version device access status low high : U8)
        (content : List U8) (information : ControlInformation) (reverse : Bool) (number : Nat),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: content →
        ProductionLongApplication.Route ci information reverse →
        MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number →
        ∃ header bytes, header.identification_number.number.val = number ∧
          header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = content ∧
          parse strict wire = ok (if ProductionAflLong.modeByteAllowed high then
            .Ok ⟨frame, some (.VariableDataStructureWithLongTplHeader none (some body) header bytes), none, none⟩
          else ProductionWiredPayload.packetResult strict frame (.Err ProductionAflFinish.Failure)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci a b c d m0 m1 version device access status low high content information reverse number
    accepted transport supported identity
  have outer : body.val.head? = some 0x90#u8 := by simp [bytes]
  obtain ⟨transportHeader, ciphertext, identification, _, _, _, _, _, _, _, config, suffix, retained⟩ :=
    ProductionAflLong.retained_payload body strict outer header accepted
      ci a b c d m0 m1 version device access status low high content transport information reverse supported number identity
  rw [ProductionAflNested.public_dispatch body strict outer] at retained
  refine ⟨transportHeader, ciphertext, identification, config, suffix, ?_⟩
  rw [ran, retained]
  by_cases allowed : ProductionAflLong.modeByteAllowed high
  · have protectedEq := protected_mode _ ((ProductionAflLong.mode_byte _ low high config).2 allowed)
    simp [allowed, ProductionWiredPayload.packetResult, RootRecordSelection.selectedRecords, protectedEq]
  · simp [allowed]

theorem short_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ (fields : AflHeaderProof.HeaderFields) (ci access status low high : U8) (rest content : List U8),
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: rest →
        ProductionShortApplication.ShortCI ci →
        fields.transport.drop (ProductionShortApplication.headerStart ci).val = access :: status :: low :: high :: content →
        ∃ header bytes, header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = content ∧
          parse strict wire = ok (if ProductionAflLong.modeByteAllowed high then
            .Ok ⟨frame, some (.VariableDataStructureWithShortTplHeader none (some body) header bytes), none, none⟩
          else ProductionWiredPayload.packetResult strict frame (.Err ProductionAflFinish.Failure)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci access status low high rest content accepted transport supported headerShape
  have outer : body.val.head? = some 0x90#u8 := by simp [bytes]
  have decoded := ProductionAflShort.public_outcome body strict outer header accepted ci rest transport supported
  rw [ProductionAflNested.public_dispatch body strict outer] at decoded
  let cfg := core.num.U16.from_le_bytes (Array.make 2#usize [low, high])
  let transportHeader : ShortTplHeader := ⟨ci, access, status, ⟨cfg⟩⟩
  let ciphertext := ProductionAflNested.transportSlice content
  have config : transportHeader.configuration_field.raw.val = low.val + 256 * high.val := by
    have packed := WireBytes.littleEndianWord low high
    change (ok cfg : Result U16) ⦃ value => value.val = low.val + 256 * high.val ⦄ at packed
    exact (spec_ok cfg).mp packed
  have inner := ProductionAflNested.accepted_transport_bytes body strict header accepted
  have present : content.length ≤ header.transport.length := by
    have width := congrArg List.length headerShape
    simp only [List.length_drop, List.length_cons] at width
    omega
  have received : header.transport.length ≤ Usize.max := by
    rw [← inner]
    exact (ProductionAflNested.transportSlice header.transport).property
  have payloadBytes : ciphertext.val = content := by
    simp [ciphertext, ProductionAflNested.transportSlice, List.take_of_length_le (present.trans received)]
  rw [ran, decoded]
  refine ⟨transportHeader, ciphertext, config, payloadBytes, ?_⟩
  simp only [ProductionAflShort.expected, inner, headerShape, bind_ok]
  change ok (ProductionWiredPayload.packetResult strict frame
      (ProductionAflFinish.attach body (.VariableDataStructureWithShortTplHeader none none transportHeader ciphertext))) = _
  by_cases allowed : ProductionAflLong.modeByteAllowed high
  · have mode := (ProductionAflLong.mode_byte transportHeader low high config).2 allowed
    have protectedEq := protected_mode _ mode
    simp [allowed, ProductionAflFinish.attach, mode, ProductionWiredPayload.packetResult,
      RootRecordSelection.selectedRecords, RootRecordSelection.linkEncrypted, protectedEq]
  · have mode : ¬ ProductionAflFinish.modeAllowed transportHeader :=
      fun used => allowed ((ProductionAflLong.mode_byte _ low high config).1 used)
    simp [allowed, ProductionAflFinish.attach, mode]

#print axioms short_from_wire

#print axioms long_from_wire

end ProductionWiredAflCiphertext
