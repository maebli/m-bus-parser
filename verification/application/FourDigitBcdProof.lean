import PublicRecordHeaderProof
import UnsignedBcdRecordCoreProof
import RecordIteratorProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace FourDigitBcd

open UnsignedBcd (pack)

theorem public_record (data : Slice U8) (header : Option LongTplHeader)
    (first second : Fin 100) (tail : List U8) (wire : data.val = recordBytes first second ++ tail)
    (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (unsigned first second (FieldDecode.bcdLsbOrder header)) 1#i32 = ok value) :
    publicRecord data header ⦃ recordAgrees first second value ⦄ := by
  apply public_spec
  apply spec_mono (parsed_record data header first second tail wire metadata value convert)
  rintro ⟨_, _⟩ checked
  exact checked.1

def stepAgrees (first second : Fin 100) (value : F64) (start : Nat) :
    Option (core.result.Result DataRecord DataRecordError) × Usize → Prop :=
  fun (record, next) =>
    (∃ result, record = some result ∧ recordAgrees first second value result) ∧ next.val = start + 4

theorem next_record_value (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (first second : Fin 100) (tail : List U8)
    (wire : data.val.drop cursor.val = recordBytes first second ++ tail)
    (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (unsigned first second (FieldDecode.bcdLsbOrder header)) 1#i32 = ok value) :
    next_record data header cursor ⦃ stepAgrees first second value cursor.val ⦄ := by
  apply spec_mono (step_of_parse data header cursor (pack first) (pack second) tail wire _
    (parsed_record (data.drop cursor) header first second tail (by simpa using wire) metadata value convert))
  rintro ⟨record, next⟩ ⟨agreed, advanced, _⟩
  exact ⟨agreed, advanced⟩

theorem first_step_with_and_without_header (data : Slice U8) (header : LongTplHeader)
    (first second : Fin 100) (tail : List U8) (wire : data.val = recordBytes first second ++ tail)
    (mode2 : header.lsb_order = true) (metadata : VolumeMetadata) (bare contextual : F64)
    (convertBare : bcd_number_to_float (unsigned first second false) 1#i32 = ok bare)
    (convertContext : bcd_number_to_float (unsigned first second true) 1#i32 = ok contextual) :
    ((do
      let it ← DataRecords.Insts.CoreConvertFromSharedASliceU8.from data
      next_record it.data it.long_tpl_header it.offset) ⦃ stepAgrees first second bare 0 ⦄) ∧
    ((do
      let it ← parse_data_records_with_header data header
      next_record it.data it.long_tpl_header it.offset) ⦃ stepAgrees first second contextual 0 ⦄) := by
  constructor
  · rw [RecordIterator.from_slice_correct]
    simp only [bind_ok]
    exact next_record_value data none 0#usize first second tail (by simpa using wire) metadata bare convertBare
  · rw [RecordIterator.parse_data_records_with_header_correct]
    simp only [bind_ok]
    apply next_record_value data (some header) 0#usize first second tail (by simpa using wire) metadata contextual
    simpa [FieldDecode.bcdLsbOrder, mode2] using convertContext

#print axioms first_step_with_and_without_header
#print axioms next_record_value
#print axioms public_record

end FourDigitBcd
