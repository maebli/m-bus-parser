import ProductionBcdRecordProof
import ProductionTextRecordCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor primary_field first_ordinary)
open ProductionBcdRecord (valueObservation valueAgreement preserving_field_result)

namespace ProductionTextRecord

theorem next_text (input : Slice U8) (header : Option LongTplHeader) (code tag : U8)
    (payload : List U8) (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        valueObservation input (total tag) (expected tag payload order) item count ⦄ :=
  next_text_ordered input (ProductionBcd.headerOrder header) code tag payload wire eligible bounded

theorem next_text_bytes (input : Slice U8) (header : Option LongTplHeader) (code tag : U8)
    (payload : List U8) (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) (fits : tag.val ≤ payload.length) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record text, StepResult ⟨0#usize, input, order⟩ (.Ok record) (total tag) result ∧
        record.data.value = some (.Text text) ∧
        text.bytes.val = payload.take tag.val ∧ text.msb_first = order ∧
        characterBytes text = textBytes order payload tag ∧
        result.2.data.val.drop result.2.offset.val = payload.drop tag.val ⦄ :=
  next_text_bytes_ordered input (ProductionBcd.headerOrder header) code tag payload wire eligible bounded fits

theorem missing_length_next (input : Slice U8) (header : Option LongTplHeader) (code : U8)
    (wire : input.val = [0x0D#u8, code]) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃
      StepResult ⟨0#usize, input, order⟩ (.Err .InsufficientData) input.len ⦄ :=
  missing_length_ordered input (ProductionBcd.headerOrder header) code wire eligible

theorem complete_text (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (header : Option LongTplHeader) (code tag : U8)
    (payload : List U8) (selected : block.data_records = ok (some ⟨0#usize, input, ProductionBcd.headerOrder header⟩))
    (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) :
    let order := ProductionBcd.headerOrder header
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      valueObservation input (total tag) (expected tag payload order) item count ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  ProductionBcdRecord.complete_from_next ascii block input _ _ selected
    (next_text input header code tag payload wire eligible bounded)

theorem complete_clear_long_text (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (code tag : U8) (payload : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : input.val = 0x0D#u8 :: code :: tag :: payload)
    (eligible : Eligible code) (bounded : tag.val ≤ 191) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (item :: rest) final ∧
      valueObservation input (total tag) (expected tag payload header.lsb_order) item count ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_text ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input (some header) code tag payload _ wire eligible bounded
  rw [selects_records]
  simp [selection, clear, ProductionBcd.headerOrder]

#print axioms primary_not_inverse
#print axioms field_text
#print axioms next_text
#print axioms next_text_bytes
#print axioms missing_length_next
#print axioms complete_text
#print axioms complete_clear_long_text

end ProductionTextRecord
