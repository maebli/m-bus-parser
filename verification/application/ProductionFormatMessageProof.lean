import ProductionFormatPaddingProof
import ProductionMessagePublicProof
import ProductionFormatValidationProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core compact

namespace ProductionFormatMessage

def agrees (valid : List U8 → Bool) (wire : List U8) :
    core.result.Result ApplicationPayload ApplicationLayerError → Prop
  | .Ok (.Format frame) => ProductionFormatFrame.agrees valid wire (.Ok frame)
  | .Err error => ProductionFormatFrame.agrees valid wire (.Err error)
  | _ => False

theorem format_exact (payload : Slice U8)
    (ascii : ProductionVifWire.AsciiLaw) (returns : ProductionFormatValidation.MetadataReturns) :
    ApplicationMessage.proof_format_payload payload ⦃ agrees ProductionFormatValidation.validDescriptors payload.val ⦄ := by
  unfold ApplicationMessage.proof_format_payload
  apply spec_bind (ProductionFormatFrame.parse_correct payload _ (ProductionFormatValidation.validation_exact ascii returns) padding_exact)
  intro decoded checked
  cases decoded <;> simpa [agrees, spec_ok] using checked

theorem public_decode_payload (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false) (protocol : message.protocol = .Format)
    (ascii : ProductionVifWire.AsciiLaw) (returns : ProductionFormatValidation.MetadataReturns) :
    message.decode_payload payload ⦃ agrees ProductionFormatValidation.validDescriptors payload.val ⦄ := by
  simpa [ApplicationMessage.decode_payload, ProductionMessage.no_verification message clear,
    protocol, ApplicationMessage.proof_message_payload] using format_exact payload ascii returns

theorem public_decode (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false) (protocol : message.protocol = .Format)
    (ascii : ProductionVifWire.AsciiLaw) (returns : ProductionFormatValidation.MetadataReturns) :
    message.decode ⦃ agrees ProductionFormatValidation.validDescriptors message.payload.val ⦄ := by
  simpa [ApplicationMessage.decode, clear] using
    public_decode_payload message message.payload clear protocol ascii returns

theorem short_payload (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false) (protocol : message.protocol = .Format)
    (short : payload.val.length < 3) :
    message.decode_payload payload = ok (.Err .InsufficientData) := by
  simp [ApplicationMessage.decode_payload, ProductionMessage.no_verification message clear,
    protocol, ApplicationMessage.proof_message_payload, ApplicationMessage.proof_format_payload,
    ProductionFormatFrame.short_input payload short]

noncomputable def rawOutcome (wire : Slice U8) :
    Result (core.result.Result UserDataBlock ApplicationLayerError) := do
  let body := wire.drop 1#usize
  let parsed ← compact.FormatFrame.parse body
  match parsed with
  | .Err error => ok (.Err error)
  | .Ok _ => ok (.Ok (.ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, body⟩))

theorem message_from_wire (wire : Slice U8) (strict : Bool) (head : wire.val.head? = some 0x69#u8) :
    (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire) =
      rawOutcome wire := by
  rw [ProductionMessage.validated_frame_from_wire wire strict 0x69#u8 .Format head (Or.inl ⟨rfl, rfl⟩)]
  simp [ProductionMessage.validatedFrame, ApplicationMessage.proof_message_payload,
    ApplicationMessage.proof_format_payload, rawOutcome]
  congr 1
  funext parsed
  cases parsed <;> simp

def publicAgreement (wire : Slice U8) : core.result.Result UserDataBlock ApplicationLayerError → Prop
  | .Err error => ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors
      (wire.drop 1#usize).val (.Err error)
  | .Ok block => block = .ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, wire.drop 1#usize⟩ ∧
      ∃ frame, ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors
        (wire.drop 1#usize).val (.Ok frame)

theorem public_result (wire : Slice U8) (strict : Bool) (head : wire.val.head? = some 0x69#u8)
    (ascii : ProductionVifWire.AsciiLaw) (metadata : ProductionFormatValidation.MetadataReturns) :
    (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire)
      ⦃ publicAgreement wire ⦄ := by
  rw [message_from_wire wire strict head]
  unfold rawOutcome
  apply spec_bind (ProductionFormatFrame.parse_correct (wire.drop 1#usize) _
    (ProductionFormatValidation.validation_exact ascii metadata) padding_exact)
  intro result checked
  cases result with
  | Err error => simpa [publicAgreement, spec_ok] using checked
  | Ok frame =>
    rw [spec_ok]
    exact ⟨rfl, frame, checked⟩

#print axioms public_result

theorem accepted_wire_partition (wire : Slice U8) (strict : Bool) (head : wire.val.head? = some 0x69#u8)
    (ascii : ProductionVifWire.AsciiLaw) (metadata : ProductionFormatValidation.MetadataReturns) (block : UserDataBlock)
    (accepted : (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire) =
      ok (.Ok block)) :
    ∃ frame records last, FormatFrame.parse (wire.drop 1#usize) = ok (.Ok frame) ∧
      block = .ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, wire.drop 1#usize⟩ ∧
      ProductionFormatValidation.Prefix ⟨frame.descriptors⟩ records last ∧ last.remaining.val = [] ∧
      records.flatMap (fun record => record.raw_bytes.val) = frame.descriptors.val ∧
      records.length ≤ frame.descriptors.val.length := by
  rw [message_from_wire wire strict head] at accepted
  unfold rawOutcome at accepted
  obtain ⟨result, parsed, assembled⟩ := ProductionDescriptors.bind_returned accepted
  cases result with
  | Err error => simp at assembled
  | Ok frame =>
    have interpreted := ProductionFormatFrame.parse_correct (wire.drop 1#usize) _
      (ProductionFormatValidation.validation_exact ascii metadata) padding_exact
    rw [parsed, spec_ok] at interpreted
    have valid := ProductionFormatFrame.accepted_descriptors _ _ _ interpreted
    obtain ⟨flag, run⟩ := ProductionFormatValidation.run_exists ascii metadata ⟨frame.descriptors⟩
    rw [ProductionFormatValidation.wire_agreement run] at valid
    subst flag
    obtain ⟨records, last, trace, empty, accounted, bound⟩ := ProductionFormatValidation.accepted_partition run
    exact ⟨frame, records, last, parsed, by simpa using assembled.symm, trace, empty, accounted, bound⟩

#print axioms accepted_wire_partition

#print axioms message_from_wire
#print axioms padding_exact
#print axioms short_payload
#print axioms public_decode
#print axioms public_decode_payload

end ProductionFormatMessage
