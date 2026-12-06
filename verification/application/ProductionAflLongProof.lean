import ProductionAflNestedProof
import AflLongApplicationProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core

namespace ProductionAflLong

def finished (outer : Slice U8) (parsed : ProductionAuthentication.Application) :
    ProductionAuthentication.Application :=
  match parsed with
  | .Err error => .Err error
  | .Ok value => ProductionAflFinish.attach outer value

theorem public_outcome (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci : U8) (tail : List U8) (wire : fields.transport = ci :: tail)
    (control : ControlInformation) (reverse : Bool)
    (route : ProductionLongApplication.Route ci control reverse) :
    ∃ nested, ProductionLongApplication.agrees ci reverse tail nested ∧
      (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
        ok (finished data nested) := by
  rw [ProductionAflNested.public_dispatch data strict outer]
  let transport := ProductionAflNested.transportSlice fields.transport
  have transported : transport.val = ci :: tail :=
    (ProductionAflNested.accepted_transport_bytes data strict fields accepted).trans wire
  have head : transport.val.head? = some ci := by simp [transported]
  have ordinary : ci ≠ 0x90#u8 := by cases route <;> decide
  have routed := ProductionAflNested.inner_exact transport strict ci head ordinary
  have checked := ProductionLongApplication.public_correct transport strict ci control reverse route tail transported
  change ∃ nested, ProductionLongApplication.agrees ci reverse tail nested ∧
    ProductionAflNested.outcome data strict = ok (finished data nested)
  unfold ProductionAflNested.outcome
  rw [accepted]
  simp only
  rw [← routed]
  generalize evaluated : UserDataBlock.parse transport strict = result at checked ⊢
  cases result using Result.cases with
  | div => simp at checked
  | vis e k => simp at checked
  | ret nested =>
    rw [spec_ok] at checked
    refine ⟨nested, checked, ?_⟩
    cases nested <;> simp [finished]

def modeByteAllowed (high : U8) : Prop :=
  high.val % 32 = 7 ∨ high.val % 32 = 10 ∨ high.val % 32 = 13

instance (high : U8) : Decidable (modeByteAllowed high) := by
  unfold modeByteAllowed
  infer_instance

theorem mode_byte (header : ShortTplHeader) (low high : U8)
    (configuration : header.configuration_field.raw.val = low.val + 256 * high.val) :
    ProductionAflFinish.modeAllowed header ↔ modeByteAllowed high := by
  have lowBound : low.val < 256 := by scalar_tac
  have highByte : header.configuration_field.raw.val / 256 = high.val := by omega
  simp [ProductionAflFinish.modeAllowed, modeByteAllowed, highByte]

theorem retained_payload (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (wire : fields.transport = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device ::
      access :: status :: low :: high :: payload)
    (control : ControlInformation) (reverse : Bool)
    (route : ProductionLongApplication.Route ci control reverse) (number : Nat)
    (identification : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number) :
    ∃ header bytes, header.identification_number.number.val = number ∧
      ProductionManufacturerCode.agrees (WireManufacturerOrder.word m0 m1 reverse) header.manufacturer ∧
      header.version = version ∧ DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
      header.lsb_order = reverse ∧ header.short_tpl_header.control_information = ci ∧
      header.short_tpl_header.access_number = access ∧ header.short_tpl_header.status = status ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = payload ∧
      (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
        ok (if modeByteAllowed high then
          .Ok (.VariableDataStructureWithLongTplHeader none (some data) header bytes)
          else .Err ProductionAflFinish.Failure) := by
  obtain ⟨nested, checked, result⟩ := public_outcome data strict outer fields accepted ci _ wire control reverse route
  simp only [ProductionLongApplication.agrees, identification] at checked
  obtain ⟨header, bytes, rfl, id, manufacturer, versionByte, deviceByte, order, tag,
    accessByte, statusByte, configuration, suffix⟩ := checked
  have allowed := mode_byte header.short_tpl_header low high configuration
  refine ⟨header, bytes, id, manufacturer, versionByte, deviceByte, order, tag, accessByte,
    statusByte, configuration, suffix, ?_⟩
  simpa [finished, ProductionAflFinish.attach, allowed] using result

theorem truncated_identification (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci : U8) (tail : List U8) (wire : fields.transport = ci :: tail)
    (control : ControlInformation) (reverse : Bool)
    (route : ProductionLongApplication.Route ci control reverse) (truncated : tail.length < 4) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (.Err .InsufficientData) := by
  obtain ⟨nested, checked, result⟩ := public_outcome data strict outer fields accepted ci tail wire control reverse route
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals simp [ProductionLongApplication.agrees] at checked
  all_goals first | simpa [checked, finished] using result | (simp at truncated; omega)

theorem invalid_identification (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci a b c d : U8) (tail : List U8) (wire : fields.transport = ci :: a :: b :: c :: d :: tail)
    (control : ControlInformation) (reverse : Bool)
    (route : ProductionLongApplication.Route ci control reverse) (partialId : Nat)
    (decoded : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .error partialId) :
    ∃ value : U32, value.val = partialId ∧
      (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
        ok (.Err (.IdentificationNumberError (ProductionLongApplication.idBytes a b c d reverse) value)) := by
  obtain ⟨nested, checked, result⟩ := public_outcome data strict outer fields accepted ci _ wire control reverse route
  simp only [ProductionLongApplication.agrees, decoded] at checked
  obtain ⟨value, agreement, rfl⟩ := checked
  exact ⟨value, agreement, by simpa [finished] using result⟩

theorem truncated_transport (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci a b c d : U8) (tail : List U8) (wire : fields.transport = ci :: a :: b :: c :: d :: tail)
    (control : ControlInformation) (reverse : Bool)
    (route : ProductionLongApplication.Route ci control reverse) (number : Nat)
    (decoded : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d reverse).val.reverse = .ok number)
    (truncated : tail.length < 8) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (.Err .InsufficientData) := by
  obtain ⟨nested, checked, result⟩ := public_outcome data strict outer fields accepted ci _ wire control reverse route
  rcases tail with _ | ⟨m0, _ | ⟨m1, _ | ⟨version, _ | ⟨device, _ | ⟨access, _ |
    ⟨status, _ | ⟨low, _ | ⟨high, payload⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [ProductionLongApplication.agrees, decoded] at checked
  all_goals first | simpa [checked, finished] using result | (simp at truncated; omega)

#print axioms truncated_transport
#print axioms truncated_identification
#print axioms invalid_identification
#print axioms public_outcome
#print axioms retained_payload

end ProductionAflLong
