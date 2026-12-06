import IdentificationOnWirelessDiagnostics
import WirelessAddressOnDiagnostics

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer
open wireless_mbus_link_layer.m_bus_core

namespace ProductionWirelessDiagnostics

abbrev Digits := Aeneas.Std.Array U8 4#usize
noncomputable abbrev legacyDecode := ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from

def identificationBytes (data : Slice U8) : Option Digits :=
  if enough : 6 ≤ data.val.length then
    some (Array.make 4#usize ((data.val.drop 2).take 4) (by
      change ((data.val.drop 2).take 4).length = 4
      simp only [List.length_take, List.length_drop]
      omega))
  else none

def expected (error : FrameError) (data : Slice U8) : DetailedFrameError :=
  match error with
  | .TooShort =>
    match identificationBytes data with
    | none => .Frame error
    | some bytes =>
      match MeterIdentification.decimalValue 0 bytes.val.reverse with
      | .ok _ => .Frame error
      | .error _ => .InvalidIdentificationNumber bytes
  | _ => .Frame error

theorem identification_is_err (bytes : Digits) :
    (do let result ← IdentificationNumber.from_bcd_hex_digits bytes
        core.result.Result.is_err result) =
      ok (match MeterIdentification.decimalValue 0 bytes.val.reverse with
        | .ok _ => false
        | .error _ => true) := by
  have checked := MeterIdentification.identification_correct bytes
  unfold IdentificationNumber.from_bcd_hex_digits
  cases raw : bcd_hex_digits_to_u32 bytes with
  | div => simp [raw] at checked
  | vis _ _ => simp [raw] at checked
  | ret result =>
    rw [raw, spec_ok] at checked
    cases result with
    | Ok value =>
      change MeterIdentification.decimalValue 0 bytes.val.reverse = .ok value.val at checked
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.is_err,
        read_discriminant, checked]
    | Err error =>
      cases error <;> simp only [MeterIdentification.hasValue] at checked
      case IdentificationNumberError digits known =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.result.Result.is_err, read_discriminant, checked.2]

private theorem compares_short (error : FrameError) :
    FrameError.Insts.CoreCmpPartialEqFrameError.eq error .TooShort =
      ok (match error with | .TooShort => true | _ => false) := by
  cases error <;> simp [FrameError.Insts.CoreCmpPartialEqFrameError.eq,
    FrameError.read_discriminant]

theorem classify (error : FrameError) (data : Slice U8) :
    DetailedFrameError.with_identification error data = ok (expected error data) := by
  cases error <;> simp only [DetailedFrameError.with_identification, expected, compares_short,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  case TooShort =>
    let bytes := (data.val.drop 2).take 4
    let captured := Slice.from bytes (by simp [bytes]; scalar_tac)
    by_cases long : 6 ≤ data.val.length
    · have range :
          core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) data ⟨2#usize, 6#usize⟩ =
            ok (some captured) := by
        change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨2#usize, 6#usize⟩ data = _
        unfold core.slice.index.SliceIndexRangeUsizeSlice.get
        have bounds : 2#usize ≤ 6#usize ∧ (6#usize).val ≤ data.length := ⟨by decide, by simpa using long⟩
        rw [ite_eq_left bounds]
        simp [captured, bytes, List.slice]
      have width : bytes.length = 4 := by
        simp only [bytes, List.length_take, List.length_drop]
        omega
      let digits := Array.make 4#usize bytes width
      have array : core.array.TryFromSharedArraySlice.try_from 4#usize captured = ok (.Ok digits) := by
        have size : captured.len = 4#usize := UScalar.eq_of_val_eq (by simp [captured, width])
        simp [core.array.TryFromSharedArraySlice.try_from, size, digits, captured, Array.make]
      have captures : identificationBytes data = some digits := by
        unfold identificationBytes
        rw [dite_eq_left long]
      simp only [range, bind_ok, array, captures]
      have checked := identification_is_err digits
      cases decoded : IdentificationNumber.from_bcd_hex_digits digits with
      | div => simp [decoded] at checked
      | vis _ _ => simp [decoded] at checked
      | ret value =>
        rw [decoded, bind_ok] at checked
        rw [bind_ok, checked, bind_ok]
        cases MeterIdentification.decimalValue 0 digits.val.reverse <;> simp
    · have range :
          core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) data ⟨2#usize, 6#usize⟩ =
            ok none := by
        change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨2#usize, 6#usize⟩ data = _
        unfold core.slice.index.SliceIndexRangeUsizeSlice.get
        exact ite_eq_right (by simpa using long)
      have absent : identificationBytes data = none := by
        unfold identificationBytes
        rw [dite_eq_right long]
      simp [range, absent]

def legacyError : DetailedFrameError → FrameError
  | .Frame error => error
  | .InvalidIdentificationNumber _ => .TooShort

theorem legacy_from_detailed (error : DetailedFrameError) :
    FrameError.Insts.CoreConvertFromDetailedFrameError.from error = ok (legacyError error) := by
  cases error <;> rfl

theorem classified_error_projects_to_legacy (error : FrameError) (data : Slice U8) :
    legacyError (expected error data) = error := by
  cases error <;> simp [expected, legacyError]
  case TooShort =>
    cases identificationBytes data with
    | none => rfl
    | some bytes => cases classified : MeterIdentification.decimalValue 0 bytes.val.reverse <;> simp [classified]

theorem classify_round_trip (error : FrameError) (data : Slice U8) :
    (do let diagnostic ← DetailedFrameError.with_identification error data
        FrameError.Insts.CoreConvertFromDetailedFrameError.from diagnostic) = ok error := by
  rw [classify, bind_ok, legacy_from_detailed, classified_error_projects_to_legacy]

theorem manufacturer_assessment (data : Slice U8) :
    ManufacturerId.parse_detailed data = (do
      let legacy ← legacyDecode data
      ok (match legacy with
        | .Ok id => .Ok id
        | .Err error => .Err (expected error data))) := by
  unfold ManufacturerId.parse_detailed
  congr 1
  funext legacy
  cases legacy <;> simp [core.result.Result.map_err,
    ManufacturerId.parse_detailed.closure.Insts.CoreOpsFunctionFnOnceTupleFrameErrorDetailedFrameError.call_once, classify]

theorem manufacturer_failure (data : Slice U8) (error : FrameError)
    (legacy : legacyDecode data = ok (.Err error)) :
    ManufacturerId.parse_detailed data = ok (.Err (expected error data)) := by
  rw [manufacturer_assessment, legacy, bind_ok]

theorem manufacturer_success (data : Slice U8) (id : ManufacturerId)
    (legacy : legacyDecode data = ok (.Ok id)) :
    ManufacturerId.parse_detailed data = ok (.Ok id) := by
  rw [manufacturer_assessment, legacy, bind_ok]

theorem public_exact (data : Slice U8) :
    ManufacturerId.parse_detailed data = (do
      let address ← ProductionWirelessAddress.decode data.val
      ok (match address with
        | .Ok id => .Ok id
        | .Err error => .Err (expected error data))) := by
  rw [manufacturer_assessment]
  unfold legacyDecode
  rw [ProductionWirelessAddress.source_exact]

#print axioms classify
#print axioms manufacturer_assessment
#print axioms classify_round_trip
#print axioms public_exact

end ProductionWirelessDiagnostics
