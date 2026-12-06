import FourDigitBcdCoreProof
import RecordBcdFieldProof
import UnsignedBcdReversalProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace FourDigitBcd

open UnsignedBcd (pack)

def magnitude (first second : Fin 100) (useWireOrder : Bool) : Nat :=
  if useWireOrder then 100 * first.val + second.val else 100 * second.val + first.val

theorem orders_agree (first second : Fin 100) :
    magnitude first second true = magnitude first second false ↔ first = second := by
  simp only [magnitude, ite_true, Bool.false_eq_true, ite_false, Fin.ext_iff]
  omega

def mismatchCount : Nat :=
  ((List.finRange 100).map fun first =>
    (List.finRange 100).countP fun second =>
      decide (magnitude first second true ≠ magnitude first second false)).sum

theorem mismatch_count : mismatchCount = 9900 := by
  have perPair (first : Fin 100) :
      (List.finRange 100).countP (fun second => decide (first ≠ second)) = 99 := by
    have one := List.nodup_iff_count_eq_one.mp (List.nodup_finRange 100) first (List.mem_finRange first)
    have total := List.length_eq_countP_add_countP (l := List.finRange 100) (fun second => second == first)
    rw [← List.count_eq_countP, one, List.length_finRange] at total
    simp only [beq_iff_eq, ne_comm] at total
    omega
  simp only [mismatchCount, ne_eq, orders_agree, perPair]
  change ((List.finRange 100).map (Function.const _ 99)).sum = 9900
  rw [List.map_const, List.length_finRange, List.sum_replicate_nat]

theorem rust_magnitude (bytes : Slice U8) (first second : Fin 100) (useWireOrder : Bool)
    (wire : bytes.val = [pack first, pack second]) :
    bcd_integer_magnitude bytes useWireOrder ⦃ result =>
      ∃ value : U64, result = .Ok (value, false) ∧ value.val = magnitude first second useWireOrder ⦄ := by
  have checked := UnsignedBcd.rust_magnitude bytes [first, second] useWireOrder wire (by simp)
  cases useWireOrder <;>
    simpa [UnsignedBcd.magnitude, UnsignedBcd.wirePairs, UnsignedBcd.littleValue,
      magnitude, Nat.add_comm] using checked

def unsigned (first second : Fin 100) (useWireOrder : Bool) : U64 :=
  U64.ofNatCore (magnitude first second useWireOrder) (by
    change _ < 2 ^ 64
    have := first.isLt
    have := second.isLt
    cases useWireOrder <;> simp [magnitude] <;> omega)

theorem field_before_conversion (input : Slice U8) (header : Option LongTplHeader)
    (first second : Fin 100) (tail : List U8) (wire : input.val = pack first :: pack second :: tail) :
    DataFieldCoding.BCD4Digit.parse input header = (do
      let value ← bcd_number_to_float (unsigned first second (FieldDecode.bcdLsbOrder header)) 1#i32
      ok (.Ok ⟨some (.Number value), 2#usize⟩)) := by
  rw [FieldDecode.fixedBcdDispatch .BCD4Digit input header 4#usize rfl]
  let segment : Slice U8 := .from (input.val.take 2) (by scalar_tac)
  have bytes : segment.val = [pack first, pack second] := by simp [segment, wire]
  have returns : bcd_integer_magnitude segment (FieldDecode.bcdLsbOrder header) =
      ok (.Ok (unsigned first second (FieldDecode.bcdLsbOrder header), false)) := by
    have correct := rust_magnitude segment first second (FieldDecode.bcdLsbOrder header) bytes
    cases computed : bcd_integer_magnitude segment (FieldDecode.bcdLsbOrder header) with
    | ret result =>
      rw [computed, spec_ok] at correct
      obtain ⟨value, rfl, eq⟩ := correct
      rw [show value = unsigned first second (FieldDecode.bcdLsbOrder header) from UScalar.eq_of_val_eq eq]
    | vis effect continuation => simp [computed] at correct
    | div => simp [computed] at correct
  have fits : 2 ≤ input.val.length := by simp [wire]
  have division : 4#usize / 2#usize = ok 2#usize := by rfl
  have rounded : core.num.Usize.div_ceil 4#usize 2#usize = ok 2#usize := by rfl
  simp [division, rounded, bcd_to_value_internal, core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, ← show segment = .from (input.val.take 2) (by scalar_tac) from rfl,
    returns]

def recordBytes (first second : Fin 100) : List U8 := [0x0A#u8, 0x13#u8, pack first, pack second]

def recordAgrees (first second : Fin 100) (value : F64) :
    core.result.Result DataRecord DataRecordError → Prop
  | .Err _ => False
  | .Ok record => record.raw_bytes.val = recordBytes first second ∧
      record.data = ⟨some (.Number value), 2#usize⟩

theorem parsed_record (data : Slice U8) (header : Option LongTplHeader)
    (first second : Fin 100) (tail : List U8) (wire : data.val = recordBytes first second ++ tail)
    (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (unsigned first second (FieldDecode.bcdLsbOrder header)) 1#i32 = ok value) :
    DataRecord.parse data header 0#usize ⦃ fun (result, used) =>
      recordAgrees first second value result ∧ used.val = 4 ⦄ := by
  obtain ⟨rawRead, processedRead⟩ := header_reads data (pack first) (pack second) tail wire metadata
  let raw := simpleHeader 0x0A#u8 0x13#u8
  let processed : ProcessedDataRecordHeader := ⟨some metadata.dif, some metadata.vif⟩
  have field : (recordCoding processed).parse (data.drop 2#usize) header =
      ok (.Ok ⟨some (.Number value), 2#usize⟩) := by
    change metadata.dif.data_field_coding.parse _ _ = _
    rw [metadata.coding, field_before_conversion _ header first second tail (by simp [wire, recordBytes]), convert]
    simp
  apply spec_mono (successful_consumption data header 0#usize raw processed 2#usize _
    rawRead processedRead rfl field (by scalar_tac))
  rintro ⟨result, used⟩ ⟨agrees, size⟩
  cases result with
  | Err error => exact False.elim agrees
  | Ok record =>
    obtain ⟨_, valueEq, bytes⟩ := agrees
    refine ⟨⟨?_, valueEq⟩, ?_⟩
    · simpa [wire, recordBytes] using bytes
    · simpa [wire, recordBytes] using size

#print axioms field_before_conversion
#print axioms rust_magnitude

end FourDigitBcd
