import ProductionWireless
import FunctionOnWireProof
import ProductionTrailingCrcProof
import WirelessAddressOnWireProof
import WirelessIdentificationOnWireProof
import ProductionWirelessDeviceProof
import WirelessManufacturerSemantics

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace ProductionWireless

noncomputable abbrev parseAddress := ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from

def asOption {α ε : Type} : core.result.Result α ε → Option α
  | .Ok x => some x
  | .Err _ => none

def OptionLaw : Prop := ∀ (value : core.result.Result m_bus_core.Function m_bus_core.FrameError),
  wireless_mbus_link_layer.core.result.Result.ok value = ok (asOption value)

theorem empty (data : Slice U8) (mode : Bool)
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok none) :
    WirelessFrame.parse data mode = ok (.Err .EmptyData) := by
  cases mode <;> simp [WirelessFrame.parse, head, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem singleton (data : Slice U8) (mode : Bool) (first : U8) (wire : data.val = [first])
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some first)) :
    WirelessFrame.parse data mode = ok (.Err .TooShort) := by
  cases mode <;> simp [WirelessFrame.parse, head, wire, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, lift, core.slice.Slice.get, core.slice.index.Usize.get]

def afterAddress (data : Slice U8) (length control : U8) (id : ManufacturerId) (endOffset : Nat)
    (result : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError) : Prop :=
  if length.val + 1 = data.val.length then
    match result with
    | .Ok frame => frame.control_field = control ∧ frame.function = asOption (WiredFrames.supportedFunction control) ∧
        frame.manufacturer_id = id ∧ frame.data.val = (data.val.drop 10).take (endOffset - 10)
    | .Err _ => False
  else match result with
    | .Err (.WrongLength expected actual) => expected.val = length.val + 1 ∧ actual.val = data.val.length
    | _ => False

private theorem address_slice (data : Slice U8) (enough : 2 ≤ data.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨2#usize⟩ data = ok (data.drop 2#usize) := by
  have bounds : (2#usize).val ≤ data.length := enough
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  simp only [bounds, ↓reduceIte]

theorem address_error (data : Slice U8) (mode : Bool) (length control : U8) (tail : List U8)
    (error : wireless_mbus_link_layer.FrameError) (wire : data.val = length :: control :: tail)
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some length))
    (address : parseAddress (data.drop 2#usize) = ok (.Err error)) :
    WirelessFrame.parse data mode = ok (.Err error) := by
  have controlAt : data[1#usize]? = some control := by simp [wire]
  have sliced := address_slice data (by simp [wire])
  unfold parseAddress at address
  cases mode <;> simp [WirelessFrame.parse, head, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, lift, core.slice.Slice.get, core.slice.index.Usize.get, controlAt, sliced, address]

theorem parsed_fields (data : Slice U8) (mode : Bool) (length control : U8) (tail : List U8) (id : ManufacturerId)
    (wire : data.val = length :: control :: tail)
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some length))
    (address : parseAddress (data.drop 2#usize) = ok (.Ok id))
    (enough : 10 ≤ data.val.length) (convert : OptionLaw) (offset : Option Usize)
    (crc : mode = true → trailing_frame_crc_start data = ok offset)
    (lower : 10 ≤ (offset.getD data.len).val) (upper : (offset.getD data.len).val ≤ data.val.length) :
    WirelessFrame.parse data mode ⦃ afterAddress data length control id
      (if mode then (offset.getD data.len).val else data.val.length) ⦄ := by
  have sliced := address_slice data (by omega)
  unfold parseAddress at address
  have controlAt : data[1#usize]? = some control := by simp [wire]
  cases offset <;> cases mode <;> simp [WirelessFrame.parse, head, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    lift, core.slice.Slice.get, core.slice.index.Usize.get, controlAt, sliced, address,
    WiredFrames.function_decoded, convert _, crc, core.option.Option.unwrap_or, Option.getD] at *
  all_goals
    apply spec_bind (Usize.add_spec (x := UScalar.cast .Usize length) (y := 1#usize) (by scalar_tac))
    intro count countValue
    have value : count.val = length.val + 1 := by simpa using countValue
    by_cases correct : count = data.len
    · have validLength : length.val + 1 = data.val.length := by simpa [Slice.len, correct] using value.symm
      simp only [correct, ↓reduceIte]
      step
      simp [afterAddress, validLength, s1_post, List.slice]
    · have mismatch : length.val + 1 ≠ data.val.length := by
        intro eqLen
        apply correct
        apply UScalar.eq_of_val_eq
        simpa [Slice.len] using value.trans eqLen
      simp [correct, afterAddress, mismatch, value, Slice.len, spec_ok]

theorem crc_free_fields (data : Slice U8) (length control : U8) (tail : List U8) (id : ManufacturerId)
    (wire : data.val = length :: control :: tail)
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some length))
    (address : parseAddress (data.drop 2#usize) = ok (.Ok id))
    (enough : 10 ≤ data.val.length) (convert : OptionLaw) :
    WirelessFrame.from_crc_free data ⦃ afterAddress data length control id data.val.length ⦄ :=
  parsed_fields data false length control tail id wire head address enough convert none
    (by simp) enough (by simp)

def payloadEnd (wire : List U8) : Nat :=
  if hasTrailingCrc wire then wire.length - 2 else wire.length

theorem compatible_fields (data : Slice U8) (length control : U8) (tail : List U8) (id : ManufacturerId)
    (wire : data.val = length :: control :: tail)
    (head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some length))
    (address : parseAddress (data.drop 2#usize) = ok (.Ok id))
    (enough : 10 ≤ data.val.length) (convert : OptionLaw) (law : ThenSomeLaw)
    (assumeTrue : wireless_mbus_link_layer.core.intrinsics.assume true = ok ()) :
    WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data
      ⦃ afterAddress data length control id (payloadEnd data.val) ⦄ := by
  have checked := trailing_crc data law assumeTrue
  cases run : trailing_frame_crc_start data with
  | vis _ _ => simp [run] at checked
  | div => simp [run] at checked
  | ret offset =>
    rw [run] at checked
    simp only [spec_ok] at checked
    have range : 10 ≤ payloadEnd data.val ∧ payloadEnd data.val ≤ data.val.length := by
      unfold payloadEnd
      split
      · rename_i present
        have long : 12 ≤ data.val.length := by
          simp [hasTrailingCrc] at present
          exact present.1
        omega
      · omega
    have endValue : (offset.getD data.len).val = payloadEnd data.val := by
      cases offset <;> cases crc : hasTrailingCrc data.val <;>
        simp_all [payloadEnd, Slice.len, Option.getD]
    have result := parsed_fields data true length control tail id wire head address enough convert offset
      (fun _ => run) (endValue ▸ range.1) (endValue ▸ range.2)
    simpa [WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from, endValue] using result

def decodeFromWire := ProductionWirelessAddress.decodeWith
  (fun word => ok (ProductionManufacturerCode.predict word))

private theorem decode_from_wire_eq : decodeFromWire = ProductionWirelessAddress.decode := by
  unfold decodeFromWire ProductionWirelessAddress.decode
  congr 1
  funext word
  exact (ProductionManufacturerCode.exact_result word).symm

private theorem manufacturer_total : ProductionWirelessAddress.ManufacturerTotal :=
  fun word => ⟨_, ProductionManufacturerCode.exact_result word⟩

def frameOutcome (data : Slice U8) (mode : Bool) :
    core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError → Prop :=
  match data.val with
  | [] => fun result => result = .Err .EmptyData
  | [_] => fun result => result = .Err .TooShort
  | length :: control :: tail => fun result =>
    ∃ address, decodeFromWire tail = ok address ∧
      match address with
      | .Err error => result = .Err error
      | .Ok id => afterAddress data length control id
          (if mode then payloadEnd data.val else data.val.length) result

private theorem identification_total : ProductionWirelessAddress.IdentificationTotal := by
  intro digits
  have checked := MeterIdentification.identification_correct digits
  unfold m_bus_core.IdentificationNumber.from_bcd_hex_digits
  cases raw : m_bus_core.bcd_hex_digits_to_u32 digits with
  | vis _ _ => simp [raw] at checked
  | div => simp [raw] at checked
  | ret result =>
    cases result <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_from_wire (data : Slice U8) (mode : Bool)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (convert : OptionLaw)
    (crcSupport : mode = true → ThenSomeLaw ∧
      wireless_mbus_link_layer.core.intrinsics.assume true = ok ()) :
    WirelessFrame.parse data mode ⦃ frameOutcome data mode ⦄ := by
  rcases wire : data.val with _ | ⟨length, _ | ⟨control, tail⟩⟩
  · have run := empty data mode (by simpa [wire] using first)
    simp [run, wire, frameOutcome, spec_ok]
  · have run := singleton data mode length wire (by simpa [wire] using first)
    simp [run, wire, frameOutcome, spec_ok]
  · have ⟨address, decoded, successLength⟩ :=
      ProductionWirelessAddress.decode_total tail manufacturer_total identification_total ProductionWirelessDevice.device_total
    have decodedWire : decodeFromWire tail = ok address := by rw [decode_from_wire_eq, decoded]
    have tailAt : (data.drop 2#usize).val = tail := by simp [wire]
    have extracted : parseAddress (data.drop 2#usize) = ok address := by
      unfold parseAddress
      rw [ProductionWirelessAddress.source_exact, tailAt, decoded]
    have head : wireless_mbus_link_layer.core.slice.Slice.first data = ok (some length) := by
      simpa [wire] using first
    cases address with
    | Err error =>
      have run := address_error data mode length control tail error wire head extracted
      simp [run, frameOutcome, wire, spec_ok, decodedWire]
    | Ok id =>
      have full := successLength id rfl
      have enough : 10 ≤ data.val.length := by
        simp only [wire, List.length_cons]
        omega
      cases mode with
      | false =>
        apply spec_mono (crc_free_fields data length control tail id wire head extracted enough convert)
        exact fun result outcome => by simpa [frameOutcome, wire, decodedWire] using outcome
      | true =>
        obtain ⟨law, assumeTrue⟩ := crcSupport rfl
        apply spec_mono (compatible_fields data length control tail id wire head extracted enough convert law assumeTrue)
        exact fun result outcome => by simpa [frameOutcome, wire, decodedWire] using outcome

theorem crc_free_from_wire (data : Slice U8)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (convert : OptionLaw) :
    WirelessFrame.from_crc_free data ⦃ frameOutcome data false ⦄ :=
  parse_from_wire data false first convert (by simp)

theorem compatible_from_wire (data : Slice U8)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (convert : OptionLaw) (law : ThenSomeLaw)
    (assumeTrue : wireless_mbus_link_layer.core.intrinsics.assume true = ok ()) :
    WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data
      ⦃ frameOutcome data true ⦄ :=
  parse_from_wire data true first convert (fun _ => ⟨law, assumeTrue⟩)

private theorem afterAddress_unique (data : Slice U8) (length control : U8) (id : ManufacturerId)
    (endOffset : Nat) (left right : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (expectedLeft : afterAddress data length control id endOffset left)
    (expectedRight : afterAddress data length control id endOffset right) : left = right := by
  by_cases lengthValid : length.val + 1 = data.val.length
  · cases left <;> cases right <;> simp [afterAddress, lengthValid] at expectedLeft expectedRight
    case Ok.Ok a b =>
      rcases expectedLeft with ⟨aControl, aFunction, aAddress, aPayload⟩
      rcases expectedRight with ⟨bControl, bFunction, bAddress, bPayload⟩
      have samePayload := Slice.ext a.data b.data (aPayload.trans bPayload.symm)
      cases a
      cases b
      simp_all
  · cases left <;> cases right <;> simp [afterAddress, lengthValid] at expectedLeft expectedRight
    case Err.Err a b =>
      cases a <;> cases b <;> simp at expectedLeft expectedRight
      case WrongLength.WrongLength initiallyLeft seenLeft initiallyRight seenRight =>
        have expected := UScalar.eq_of_val_eq (expectedLeft.1.trans expectedRight.1.symm)
        have actual := UScalar.eq_of_val_eq (expectedLeft.2.trans expectedRight.2.symm)
        simp [expected, actual]

theorem frameOutcome_unique (data : Slice U8) (mode : Bool)
    (left right : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (expectedLeft : frameOutcome data mode left) (expectedRight : frameOutcome data mode right) :
    left = right := by
  rcases wire : data.val with _ | ⟨length, _ | ⟨control, tail⟩⟩
  · simp_all [frameOutcome]
  · simp_all [frameOutcome]
  · obtain ⟨a, decodedLeft, leftShape⟩ := by simpa [frameOutcome, wire] using expectedLeft
    obtain ⟨b, decodedRight, rightShape⟩ := by simpa [frameOutcome, wire] using expectedRight
    have same : a = b := by simpa using decodedLeft.symm.trans decodedRight
    subst b
    cases a with
    | Err reason => exact leftShape.trans rightShape.symm
    | Ok id => exact afterAddress_unique data length control id _ left right leftShape rightShape

private theorem exact_of_spec (data : Slice U8) (mode : Bool)
    (run : Result (core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError))
    (output : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (verified : run ⦃ frameOutcome data mode ⦄) :
    run = ok output ↔ frameOutcome data mode output := by
  constructor
  · intro returned
    simpa [returned, spec_ok] using verified
  · intro expected
    cases run with
    | div => simp at verified
    | vis _ _ => simp at verified
    | ret actual =>
      have observed : frameOutcome data mode actual := by simpa [spec_ok] using verified
      exact congrArg ok (frameOutcome_unique data mode actual output observed expected)

theorem crc_free_exact (data : Slice U8)
    (output : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (convert : OptionLaw) :
    WirelessFrame.from_crc_free data = ok output ↔ frameOutcome data false output :=
  exact_of_spec data false _ output (crc_free_from_wire data first convert)

theorem compatible_exact (data : Slice U8)
    (output : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (convert : OptionLaw) (law : ThenSomeLaw)
    (assumeTrue : wireless_mbus_link_layer.core.intrinsics.assume true = ok ()) :
    WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data = ok output ↔
      frameOutcome data true output :=
  exact_of_spec data true _ output (compatible_from_wire data first convert law assumeTrue)

#print axioms frameOutcome_unique
#print axioms crc_free_exact
#print axioms compatible_exact

#print axioms crc_free_fields
#print axioms compatible_fields
#print axioms empty
#print axioms singleton
#print axioms address_error
#print axioms parsed_fields

end ProductionWireless
