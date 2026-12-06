import PublicRecordHeaderProof
import RecordIteratorProof
import SignedBcdRecordCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace SignedBcdRecord

open FourDigitBcd (VolumeMetadata)
open SignedBcd (packSign)
open UnsignedBcd (pack)

theorem public_record (data : Slice U8) (header : Option LongTplHeader) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail)
    (metadata : VolumeMetadata) (value : F64) (convert : FieldDecode.bcdLsbOrder header = true →
      bcd_number_to_float (signedMagnitude digit pair) (-1)#i32 = ok value) :
    publicRecord data header ⦃ agrees digit pair (FieldDecode.bcdLsbOrder header) value ⦄ := by
  apply public_spec
  apply spec_mono (parsed data header digit pair tail wire metadata value convert)
  rintro ⟨_, _⟩ checked
  exact checked.1


theorem without_header (data : Slice U8) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail) (metadata : VolumeMetadata) :
    publicRecord data none ⦃ result => result = .Err invalidSign ⦄ := by
  apply public_spec
  apply spec_mono (rejected data none digit pair tail wire metadata rfl)
  rintro ⟨_, _⟩ checked
  exact checked.1

set_option maxHeartbeats 800000 in
theorem with_mode2_header (data : Slice U8) (header : LongTplHeader) (digit : Fin 10) (pair : Fin 100)
    (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail)
    (mode2 : header.lsb_order = true) (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (signedMagnitude digit pair) (-1)#i32 = ok value) :
    publicRecord data (some header) ⦃ agrees digit pair true value ⦄ := by
  simpa [FieldDecode.bcdLsbOrder, mode2] using
    public_record data (some header) digit pair tail wire metadata value (fun _ => convert)

theorem first_step_with_and_without_header (data : Slice U8) (header : LongTplHeader)
    (digit : Fin 10) (pair : Fin 100) (tail : List U8) (wire : data.val = recordBytes digit pair ++ tail)
    (mode2 : header.lsb_order = true) (metadata : VolumeMetadata) (value : F64)
    (convert : bcd_number_to_float (signedMagnitude digit pair) (-1)#i32 = ok value) :
    ((do
      let iterator ← parse_data_records data
      next_record iterator.data iterator.long_tpl_header iterator.offset) ⦃ fun (record, next) =>
        record = some (.Err invalidSign) ∧ next.val = 4 ∧ data.val.drop next.val = tail ⦄) ∧
    ((do
      let iterator ← parse_data_records_with_header data header
      next_record iterator.data iterator.long_tpl_header iterator.offset) ⦃ fun (record, next) =>
        (∃ result, record = some result ∧ agrees digit pair true value result) ∧
        next.val = 4 ∧ data.val.drop next.val = tail ⦄) := by
  constructor
  · rw [RecordIterator.parse_data_records_correct]
    simp only [bind_ok]
    exact step_without_header data 0#usize digit pair tail (by simpa using wire) metadata
  · rw [RecordIterator.parse_data_records_with_header_correct]
    simp only [bind_ok]
    simpa [FieldDecode.bcdLsbOrder, mode2] using
      step data (some header) 0#usize digit pair tail (by simpa using wire) metadata value (fun _ => convert)

#print axioms without_header
#print axioms public_record
#print axioms first_step_with_and_without_header

end SignedBcdRecord
