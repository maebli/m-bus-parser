import ProductionBcdRecordProof
import ProductionVariableBcdCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader
open ProductionSignedRecord (Eligible primaryVib rawFor raw_primary primary_size primary_returns)
open ProductionBcdRecord (numericObservation numeric_field_result fieldAgreement)

namespace ProductionVariableBcd

theorem public_variable_bcd (input : Slice U8) (width : Width) (negative : Bool)
    (header : Option LongTplHeader) (first : input.val.head? = some (width.tag negative)) :
    DataFieldCoding.parse .VariableLength input header ⦃
      agrees input.val width negative (ProductionBcd.headerOrder header) ⦄ := by
  rw [ProductionBcd.public_order]
  exact variable_bcd_ordered input width negative _ first

theorem next_variable_bcd (input : Slice U8) (width : Width) (negative : Bool)
    (context : Option LongTplHeader) (code : U8) (payload : List U8)
    (wire : input.val = 0x0D#u8 :: code :: width.tag negative :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder context
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ item count, StepResult ⟨0#usize, input, order⟩ item count result ∧
        numericObservation input width.total (expected (width.tag negative :: payload) width negative order) item count ⦄ :=
  next_variable_bcd_ordered input width negative (ProductionBcd.headerOrder context) code payload wire eligible

theorem complete_variable_bcd (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (width : Width) (negative : Bool) (context : Option LongTplHeader)
    (code : U8) (payload : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, ProductionBcd.headerOrder context⟩))
    (wire : input.val = 0x0D#u8 :: code :: width.tag negative :: payload) (eligible : Eligible code) :
    let order := ProductionBcd.headerOrder context
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (item :: rest) final ∧
      numericObservation input width.total (expected (width.tag negative :: payload) width negative order) item count ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  ProductionBcdRecord.complete_from_next ascii block input _ _ selected
    (next_variable_bcd input width negative context code payload wire eligible)

theorem complete_clear_long_transport (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (negative : Bool)
    (code : U8) (payload : List U8) (clear : header.is_encrypted = ok false)
    (wire : input.val = 0x0D#u8 :: code :: width.tag negative :: payload) (eligible : Eligible code) :
    ∃ item count rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (item :: rest) final ∧
      numericObservation input width.total (expected (width.tag negative :: payload) width negative header.lsb_order) item count ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_variable_bcd ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input width negative (some header) code payload _ wire eligible
  rw [selects_records]
  simp [selection, clear, ProductionBcd.headerOrder]

def roundingWire : List U8 :=
  [0xC9#u8, 0x78#u8, 0x93#u8, 0x58#u8, 0x64#u8, 0x56#u8, 0x51#u8, 0x71#u8, 0x38#u8, 0x65#u8]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem rounding_difference (input : Slice U8) (wire : input.val = roundingWire) :
    (653871515664589378 : UInt64).toFloat.toBits = 0x43a226095bb7de45 ∧
    DataFieldCoding.parse .VariableLength input none ⦃ fun result =>
      ∃ datum value, result = .Ok datum ∧ datum.value = some (DataType.Number value) ∧
        datum.size.val = 10 ∧ value.toBits = 0x43a226095bb7de44 ⦄ := by
  refine ⟨by decide, ?_⟩
  have rounded : (match expected roundingWire .digits18 false false with
    | .Ok value => value.toBits
    | .Err _ => 0) = 0x43a226095bb7de44 := by decide
  apply spec_mono (public_variable_bcd input .digits18 false none (by rw [wire]; rfl))
  intro result checked
  change agrees input.val .digits18 false false result at checked
  rw [wire] at checked
  cases result with
  | Err error =>
    change expected roundingWire .digits18 false false = .Err error at checked
    rw [checked] at rounded
    contradiction
  | Ok datum =>
    obtain ⟨value, expectedValue, reading, size⟩ := checked
    rw [expectedValue] at rounded
    exact ⟨datum, value, rfl, reading, size, rounded⟩

#print axioms integer_magnitude_bound
#print axioms public_variable_bcd
#print axioms next_variable_bcd
#print axioms complete_variable_bcd
#print axioms complete_clear_long_transport
#print axioms rounding_difference

end ProductionVariableBcd
