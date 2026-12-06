import ProductionBcdRecordProof
import ProductionVariableIntegerCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor raw_primary primary_size primary_returns)
open ProductionBcdRecord (valueObservation valueAgreement value_field_result)
open ProductionIntegerPublic (binaryWidth)

namespace ProductionVariableIntegerRecord

theorem field_exact (body : Slice U8) (tag : Tag) (payload : List U8) (header : Option LongTplHeader)
    (wire : body.val = tag.byte :: payload) :
    DataFieldCoding.parse .VariableLength body header ⦃
      valueAgreement tag.used (expected tag payload (ProductionBcd.headerOrder header)) ⦄ := by
  rw [ProductionBcd.public_order]
  exact field_ordered body tag payload _ wire

theorem next_binary (input : Slice U8) (tag : Tag) (header : Option LongTplHeader)
    (code : U8) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: tag.byte :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder header
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        valueObservation input tag.total (expected tag payload order) item count ⦄ := by
  exact next_binary_ordered input tag (ProductionBcd.headerOrder header) code payload wire eligible

theorem complete_binary (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (tag : Tag) (header : Option LongTplHeader)
    (code : U8) (payload : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, ProductionBcd.headerOrder header⟩))
    (wire : input.val = 0x0D#u8 :: code :: tag.byte :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder header
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      valueObservation input tag.total (expected tag payload order) item count ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  ProductionBcdRecord.complete_from_next ascii block input _ _ selected
    (next_binary input tag header code payload wire eligible)

theorem complete_clear_long_binary (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (tag : Tag) (code : U8) (payload : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : input.val = 0x0D#u8 :: code :: tag.byte :: payload) (eligible : Eligible code) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (item :: rest) final ∧
      valueObservation input tag.total (expected tag payload header.lsb_order) item count ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_binary ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input tag (some header) code payload _ wire eligible
  rw [selects_records]
  simp [selection, clear, ProductionBcd.headerOrder]

private def lossyBits : DataType → Option UInt64
  | .LossyNumber value => some value.toBits
  | _ => none

set_option maxRecDepth 10000 in
theorem wide_sign_example :
    let low := List.replicate 8 0#u8
    lossyBits (decodedValue (low ++ [1#u8]) false) = some 0x43f0000000000000 ∧
      lossyBits (decodedValue (0xFF#u8 :: low) true) = some 0xc3f0000000000000 := by decide

#print axioms field_exact
#print axioms next_binary
#print axioms complete_binary
#print axioms complete_clear_long_binary
#print axioms wide_sign_example

end ProductionVariableIntegerRecord
