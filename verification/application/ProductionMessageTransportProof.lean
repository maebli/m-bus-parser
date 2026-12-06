import ProductionMessagePublicProof
import MessageShortTransportHeader
import MessageConfigurationProtection
import MessageIdentificationProof
import MessageManufacturerProof
import MessageDeviceProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.application_message

namespace ProductionMessageTransport

def word (low high : U8) : U16 :=
  core.num.U16.from_le_bytes (Array.make 2#usize [low, high])

def short (bytes : List U8) (ci : U8) :
    core.result.Result ShortTplHeader ApplicationLayerError :=
  match bytes with
  | access :: status :: low :: high :: _ => .Ok ⟨ci, access, status, ⟨word low high⟩⟩
  | _ => .Err .InsufficientData

theorem short_exact (input : Slice U8) (ci : U8) :
    ShortTplHeader.parse input ci = ok (short input.val ci) := by
  have checked := OmsShortTransport.parse_correct input ci
  generalize eval : ShortTplHeader.parse input ci = result at checked ⊢
  cases result using Result.cases with
  | div => simp at checked
  | vis e k => simp at checked
  | ret value =>
    rw [spec_ok] at checked
    rcases bytes : input.val with _ | ⟨access, _ | ⟨status, _ | ⟨low, _ | ⟨high, tail⟩⟩⟩⟩
    all_goals simp only [OmsShortTransport.agrees, short, bytes] at *
    all_goals try rw [checked]
    cases value with
    | Err error => contradiction
    | Ok header =>
      obtain ⟨expectedCi, expectedAccess, expectedStatus, expectedConfig⟩ := checked
      have read := WireBytes.littleEndianWord low high
      have width : (word low high).val = low.val + 256 * high.val :=
        by simpa only [lift, word, spec_ok] using read
      have config : header.configuration_field.raw = word low high :=
        UScalar.eq_of_val_eq (expectedConfig.trans width.symm)
      obtain ⟨ciField, accessField, statusField, ⟨raw⟩⟩ := header
      simp_all

noncomputable def long (bytes : List U8) (ci : U8) :
    Result (core.result.Result LongTplHeader ApplicationLayerError) := do
  match bytes with
  | id0 :: id1 :: id2 :: id3 :: low :: high :: version :: device :: rest =>
    let parsed ← IdentificationNumber.from_bcd_hex_digits (Array.make 4#usize [id0, id1, id2, id3])
    match parsed with
    | .Err error => ok (.Err error)
    | .Ok identification =>
      let manufacturer := ProductionManufacturerCode.predict (word low high)
      let deviceType ← DeviceType.Insts.CoreConvertFromU8.from device
      match short rest ci with
      | .Err error => ok (.Err error)
      | .Ok header => ok (.Ok ⟨identification, manufacturer, version, deviceType, header, false⟩)
  | _ => ok (.Err .InsufficientData)

theorem long_exact (input : Slice U8) (ci : U8) :
    LongTplHeader.parse input false ci = long input.val ci := by
  rcases bytes : input.val with _ | ⟨id0, _ | ⟨id1, _ | ⟨id2, _ | ⟨id3, _ |
    ⟨low, _ | ⟨high, _ | ⟨version, _ | ⟨device, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [LongTplHeader.parse, long, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, Slice.length, Slice.index_usize, bytes,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  congr 1
  funext parsed
  cases parsed with
  | Err error => simp
  | Ok identification =>
    simp [LongTplHeader.manufacturer_from_wire, word, short_exact, bytes,
      ProductionManufacturerCode.exact_result]
    congr 1
    funext deviceType
    cases short rest ci <;> simp

theorem identification_exact (digits : Array U8 4#usize) :
    IdentificationNumber.from_bcd_hex_digits digits ⦃ result =>
      MeterIdentification.hasValue digits (MeterIdentification.decimalValue 0 digits.val.reverse)
        (match result with
        | .Ok header => .Ok header.number
        | .Err error => .Err error) ⦄ := by
  unfold IdentificationNumber.from_bcd_hex_digits
  apply spec_bind (MeterIdentification.identification_correct digits)
  intro result checked
  cases result <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok] using checked

theorem device_returns (device : U8) :
    ∃ result, DeviceType.Insts.CoreConvertFromU8.from device = ok result :=
  ProductionWirelessDevice.device_total device

def protection : TransportHeader → Bool
  | .None => false
  | .Short header => RootRecordSelection.encrypted header.configuration_field
  | .Long header => RootRecordSelection.encrypted header.short_tpl_header.configuration_field

theorem protection_exact (header : TransportHeader) :
    header.is_encrypted = ok (protection header) := by
  cases header <;> simp [TransportHeader.is_encrypted, TransportHeader.short_header,
    ShortTplHeader.is_encrypted, protection, RootRecordSelection.configuration_exact]

noncomputable def header (width : Usize) (input : Slice U8) (ci : U8) :
    Result (core.result.Result TransportHeader ApplicationLayerError) := do
  match width.val with
  | 4 =>
    match short input.val ci with
    | .Err error => ok (.Err error)
    | .Ok value => ok (.Ok (.Short value))
  | 12 =>
    let parsed ← long input.val ci
    match parsed with
    | .Err error => ok (.Err error)
    | .Ok value => ok (.Ok (.Long value))
  | _ => ok (.Ok .None)

theorem header_exact (width : Usize) (input : Slice U8) (ci : U8) :
    ApplicationMessage.proof_message_header width input ci = header width input ci := by
  unfold ApplicationMessage.proof_message_header header
  split
  · simp_all [ApplicationMessage.proof_message_short_header, short_exact]
    cases short input.val ci <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp_all [ApplicationMessage.proof_message_long_header, long_exact]
    congr 1
    funext parsed
    cases parsed <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · split <;> simp_all

noncomputable abbrev outcome :=
  ProductionMessage.transportOutcomeWith header (fun transport => ok (protection transport))

theorem from_wire (input : Slice U8) (strict : Bool) (frame : ProductionMessage.TransportFrame)
    (head : input.val.head? = some frame.fields.1) :
    (if strict then parse_application_layer_strict_afl input else parse_application_layer input) =
      outcome input frame := by
  rw [ProductionMessage.transport_frame_from_wire input strict frame head]
  unfold ProductionMessage.transportOutcome outcome
  rw [show ApplicationMessage.proof_message_header = header from funext fun w =>
    funext fun bytes => funext fun ci => header_exact w bytes ci]
  rw [show TransportHeader.is_encrypted = fun transport => ok (protection transport) from
    funext protection_exact]

#print axioms identification_exact
#print axioms device_returns
#print axioms header_exact
#print axioms from_wire
#print axioms short_exact
#print axioms long_exact
#print axioms protection_exact

end ProductionMessageTransport
