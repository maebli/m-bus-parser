import ProductionWiredPayloadProof
import WiredAflShortProof
import WiredAflLongProof
import ProductionCiRecognitionProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer
open m_bus_core ProductionWiredRoot

namespace ProductionWiredAfl

local instance (ci : U8) : Decidable (ProductionShortApplication.ShortCI ci) := by
  unfold ProductionShortApplication.ShortCI
  infer_instance

noncomputable def predicted (body : Slice U8) (strict : Bool) :
    Option ProductionAuthentication.Application :=
  match ProductionAflNested.header body strict with
  | .Err error => some (.Err error)
  | .Ok fields =>
    match fields.transport with
    | [] => none
    | ci :: _ =>
      if ProductionCiRecognition.recognized ci.val = false then
        some (.Err (.InvalidControlInformation ci))
      else if ProductionShortApplication.ShortCI ci then
        some (ProductionAflShort.expected body (ProductionAflNested.transportSlice fields.transport) ci)
      else none

theorem predicted_exact (body : Slice U8) (strict : Bool) (application : ProductionAuthentication.Application)
    (outer : body.val.head? = some 0x90#u8) (prediction : predicted body strict = some application) :
    (if strict then parse_application_layer_strict_afl body else parse_application_layer body) = ok application := by
  cases header : ProductionAflNested.header body strict with
  | Err error =>
    have result : .Err error = application := by simpa [predicted, header] using prediction
    rw [ProductionAflNested.public_dispatch body strict outer]
    simp [ProductionAflNested.outcome, header, result]
  | Ok fields =>
    cases inner : fields.transport with
    | nil => simp [predicted, header, inner] at prediction
    | cons ci tail =>
      by_cases unknown : ProductionCiRecognition.recognized ci.val = false
      · have result : .Err (.InvalidControlInformation ci) = application := by
          simpa [predicted, header, inner, unknown] using prediction
        have outerCI : ci ≠ 0x92#u8 ∧ ci ≠ 0x93#u8 := by
          constructor <;> rintro rfl <;> contradiction
        have selected (transport : Slice U8) : ProductionApplicationEntry.controlOutcome transport ci =
            ControlInformation.from ci := by
          unfold ProductionApplicationEntry.controlOutcome
          split
          · exact False.elim (outerCI.1 rfl)
          · exact False.elim (outerCI.2 rfl)
          · rfl
        rw [← result]
        exact ProductionAflNested.rejected_nested_ci body strict outer fields header ci
          (by simp [inner]) (by rw [selected, ProductionCiRecognition.error_exact ci unknown])
      · by_cases short : ProductionShortApplication.ShortCI ci
        · have result :
              ProductionAflShort.expected body (ProductionAflNested.transportSlice fields.transport) ci =
                application := by
            simpa [predicted, header, inner, unknown, short] using prediction
          rw [← result]
          exact ProductionAflShort.public_outcome body strict outer fields header ci tail inner short
        · simp [predicted, header, inner, unknown, short] at prediction

theorem nested_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      parse strict wire = (do
        let application ← ProductionAflNested.outcome body strict
        ok (ProductionWiredPayload.packetResult strict frame application)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address _ link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  have nested := ProductionAflNested.public_dispatch body strict (by simp [bytes])
  have dispatch : (if strict then parse_application_layer_strict_afl body else parse_application_layer body) =
      ProductionApplicationEntry.outcome body strict := by
    cases strict
    · exact ProductionApplicationEntry.compatible_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
    · exact ProductionApplicationEntry.strict_afl_exact body (ProductionPublicDispatch.first_byte body)
        (ProductionPublicDispatch.authentication_marker body)
  rw [dispatch] at nested
  simpa only [nested] using ran

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ application, predicted body strict = some application →
        parse strict wire = ok (ProductionWiredPayload.packetResult strict frame application) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro application prediction
  have applied := predicted_exact body strict application (by simp [bytes]) prediction
  rw [ProductionAflNested.public_dispatch body strict (by simp [bytes])] at applied
  simpa [applied] using ran

theorem long_from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci nestedTail information reverse,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: nestedTail →
        ProductionLongApplication.Route ci information reverse →
        ∃ nested, ProductionLongApplication.agrees ci reverse nestedTail nested ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
            (ProductionAflLong.finished body nested)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci nestedTail information reverse accepted transport route
  have outer : body.val.head? = some 0x90#u8 := by simp [bytes]
  obtain ⟨nested, agrees, exactResult⟩ := ProductionAflLong.public_outcome body strict outer header
    accepted ci nestedTail transport information reverse route
  rw [ProductionAflNested.public_dispatch body strict outer] at exactResult
  exact ⟨nested, agrees, by simpa [exactResult] using ran⟩

theorem excluded_transport_from_wire (wire : Slice U8) (strict : Bool) (control length : U8)
    (function : Function) (address : Address) (rest : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: length :: rest))
    (excluded : ∀ ci, (rest.drop length.val).head? = some ci → 140 ≤ ci.val ∧ ci.val ≤ 144) :
    ∃ frame body error, ProductionWired.carries control function address (0x90#u8 :: length :: rest) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: length :: rest ∧
      ProductionAflNested.header body strict = .Err error ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (.Err error)) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    nested_from_wire wire strict control function address _ link
  cases header : ProductionAflNested.header body strict with
  | Err error =>
    exact ⟨frame, body, error, fields, hasBody, bytes, header, by simpa [ProductionAflNested.outcome, header] using ran⟩
  | Ok decoded =>
    have accept := ProductionAflNested.accepted_header body strict decoded header
    rw [bytes] at accept
    have suffix := AflHeaderProof.accepted_transport_suffix _ _ _ _ accept
    obtain ⟨ci, head, allowed⟩ := AflHeaderProof.accepted_transport_control _ _ accept
    exact False.elim (allowed (excluded ci (suffix ▸ head)))

#print axioms excluded_transport_from_wire

#print axioms long_from_wire

#print axioms nested_from_wire
#print axioms predicted_exact
#print axioms from_wire

end ProductionWiredAfl
