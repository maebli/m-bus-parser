import FourDigitBcdCoreProof
import RecordBcdFieldProof
import SignedBcdOrderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace SignedBcdRecord

open FourDigitBcd (VolumeMetadata)
open SignedBcd (packSign)
open UnsignedBcd (pack)

def recordBytes (digit : Fin 10) (pair : Fin 100) : List U8 :=
  [0x0A#u8, 0x13#u8, packSign digit, pack pair]

def signedMagnitude (digit : Fin 10) (pair : Fin 100) : U64 :=
  U64.ofNatCore (SignedBcd.magnitude digit [pair]) (by
    change _ < 18446744073709551616
    have := digit.isLt
    have := pair.isLt
    simp [SignedBcd.magnitude]
    omega)

def invalidSign : DataRecordError := .DataInformationError .InvalidValueInformation

def agrees (digit : Fin 10) (pair : Fin 100) (wireOrder : Bool) (value : F64) :
    core.result.Result DataRecord DataRecordError → Prop :=
  if wireOrder then fun result =>
    match result with
    | .Err _ => False
    | .Ok record => record.raw_bytes.val = recordBytes digit pair ∧
        record.data = ⟨some (.Number value), 2#usize⟩
  else fun result => result = .Err invalidSign

private theorem magnitude_result (bytes : Slice U8) (digit : Fin 10) (pair : Fin 100)
    (wireOrder : Bool) (bytesEq : bytes.val = [packSign digit, pack pair]) :
    bcd_integer_magnitude bytes wireOrder =
      ok (if wireOrder then .Ok (signedMagnitude digit pair, true) else .Err invalidSign) := by
  cases wireOrder with
  | false =>
    have checked := SignedBcd.rust_reverse_order bytes digit [pair] bytesEq (by simp) (by simp)
    cases computed : bcd_integer_magnitude bytes false with
    | ret result =>
      rw [computed, spec_ok] at checked
      exact congrArg ok checked
    | vis effect continuation => simp [computed] at checked
    | div => simp [computed] at checked
  | true =>
    have checked := SignedBcd.rust_wire_order bytes digit [pair] bytesEq (by simp)
    cases computed : bcd_integer_magnitude bytes true with
    | ret result =>
      rw [computed, spec_ok] at checked
      obtain ⟨value, rfl, exactValue⟩ := checked
      rw [show value = signedMagnitude digit pair from UScalar.eq_of_val_eq exactValue]
      rfl
    | vis effect continuation => simp [computed] at checked
    | div => simp [computed] at checked

theorem field_before_conversion (input : Slice U8) (header : Option LongTplHeader)
    (digit : Fin 10) (pair : Fin 100) (tail : List U8) (wire : input.val = packSign digit :: pack pair :: tail)
    : DataFieldCoding.BCD4Digit.parse input header =
      if FieldDecode.bcdLsbOrder header then
        (do
          let value ← bcd_number_to_float (signedMagnitude digit pair) (-1)#i32
          ok (core.result.Result.Ok (⟨some (.Number value), 2#usize⟩ : Data)))
      else ok (.Err invalidSign) := by
  rw [FieldDecode.fixedBcdDispatch .BCD4Digit input header 4#usize rfl]
  let segment : Slice U8 := .from (input.val.take 2) (by scalar_tac)
  have bytes : segment.val = [packSign digit, pack pair] := by simp [segment, wire]
  have returns := magnitude_result segment digit pair (FieldDecode.bcdLsbOrder header) bytes
  have fits : 2 ≤ input.val.length := by simp [wire]
  have division : 4#usize / 2#usize = ok 2#usize := rfl
  have rounded : core.num.Usize.div_ceil 4#usize 2#usize = ok 2#usize := rfl
  have negative : (-. (1#i32)) = ok ((-1)#i32) := rfl
  cases order : FieldDecode.bcdLsbOrder header <;>
    simp [order] at returns ⊢
  all_goals
    simp [division, rounded, bcd_to_value_internal, core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, ← show segment = .from (input.val.take 2) (by scalar_tac) from rfl,
      returns, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      negative]

theorem rejected (data : Slice U8) (header : Option LongTplHeader) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail)
    (metadata : VolumeMetadata) (order : FieldDecode.bcdLsbOrder header = false) :
    DataRecord.parse data header 0#usize ⦃ fun (result, used) =>
      result = .Err invalidSign ∧ used.val = 4 ⦄ := by
  obtain ⟨readRaw, readProcessed⟩ := FourDigitBcd.header_reads data (packSign digit) (pack pair) tail wire metadata
  let processed : ProcessedDataRecordHeader := ⟨some metadata.dif, some metadata.vif⟩
  have fieldRead : (recordCoding processed).parse (data.drop 2#usize) header = ok (.Err invalidSign) := by
    change metadata.dif.data_field_coding.parse _ _ = _
    rw [metadata.coding, field_before_conversion _ header digit pair tail (by simp [wire, recordBytes]), order]
    rfl
  apply spec_mono (RecordParseConsumption.field_error data header 0#usize _ processed 2#usize
    invalidSign readRaw readProcessed rfl fieldRead)
  rintro ⟨result, used⟩ ⟨rejected, usedSize⟩
  change used.val =
    RecordRecovery.expected (RecordSize.declaredSize metadata.dif.data_field_coding _) _ _ at usedSize
  exact ⟨rejected, by simpa [metadata.coding, RecordSize.declaredSize, RecordRecovery.expected, wire, recordBytes]
    using usedSize⟩

theorem parsed (data : Slice U8) (header : Option LongTplHeader) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail)
    (metadata : VolumeMetadata) (value : F64) (convert : FieldDecode.bcdLsbOrder header = true →
      bcd_number_to_float (signedMagnitude digit pair) (-1)#i32 = ok value) :
    DataRecord.parse data header 0#usize ⦃ fun (result, used) =>
      agrees digit pair (FieldDecode.bcdLsbOrder header) value result ∧ used.val = 4 ⦄ := by
  cases order : FieldDecode.bcdLsbOrder header with
  | false => exact rejected data header digit pair tail wire metadata order
  | true =>
    obtain ⟨readRaw, readProcessed⟩ := FourDigitBcd.header_reads data (packSign digit) (pack pair) tail wire metadata
    let processed : ProcessedDataRecordHeader := ⟨some metadata.dif, some metadata.vif⟩
    have fieldRead : (recordCoding processed).parse (data.drop 2#usize) header =
        ok (.Ok ⟨some (.Number value), 2#usize⟩) := by
      change metadata.dif.data_field_coding.parse _ _ = _
      rw [metadata.coding, field_before_conversion _ header digit pair tail (by simp [wire, recordBytes]),
        order]
      simp [convert order]
    apply spec_mono (successful_consumption data header 0#usize _ processed 2#usize _
      readRaw readProcessed rfl fieldRead (by scalar_tac))
    rintro ⟨result, used⟩ ⟨accepted, usedSize⟩
    cases result with
    | Err error => exact False.elim accepted
    | Ok record =>
      obtain ⟨_, valueEq, bytes⟩ := accepted
      exact ⟨⟨by simpa [wire, recordBytes] using bytes, valueEq⟩,
        by simpa [wire, recordBytes] using usedSize⟩

theorem step (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (digit : Fin 10) (pair : Fin 100) (tail : List U8)
    (wire : data.val.drop cursor.val = recordBytes digit pair ++ tail)
    (metadata : VolumeMetadata) (value : F64) (convert : FieldDecode.bcdLsbOrder header = true →
      bcd_number_to_float (signedMagnitude digit pair) (-1)#i32 = ok value) :
    next_record data header cursor ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ agrees digit pair (FieldDecode.bcdLsbOrder header) value result) ∧
      next.val = cursor.val + 4 ∧ data.val.drop next.val = tail ⦄ :=
  FourDigitBcd.step_of_parse data header cursor (packSign digit) (pack pair) tail wire _
    (parsed (data.drop cursor) header digit pair tail (by simpa using wire) metadata value convert)

theorem step_without_header (data : Slice U8) (cursor : Usize) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val.drop cursor.val = recordBytes digit pair ++ tail) (metadata : VolumeMetadata) :
    next_record data none cursor ⦃ fun (record, next) =>
      record = some (.Err invalidSign) ∧ next.val = cursor.val + 4 ∧ data.val.drop next.val = tail ⦄ := by
  apply spec_mono (FourDigitBcd.step_of_parse data none cursor (packSign digit) (pack pair) tail wire (fun result => result = .Err invalidSign)
    (rejected (data.drop cursor) none digit pair tail (by simpa using wire) metadata rfl))
  rintro ⟨record, next⟩ ⟨⟨_, exactRecord, rfl⟩, advanced, remaining⟩
  exact ⟨exactRecord, advanced, remaining⟩

#print axioms step_without_header
#print axioms step

end SignedBcdRecord
