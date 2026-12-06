import ProductionPrimaryFieldProof
import ProductionIteratorStdProof
import AssemblyOnRecordMetadata
import RecordRelabelProof
import PrimaryOnNumeric
import VifOnNumeric

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator ProductionProcessedHeader

namespace ProductionSignedRecord

theorem complete_integer (ascii : ProductionVifWire.AsciiLaw)
    (block : UserDataBlock) (input : Slice U8) (order : Bool) (width : Width) (code : U8) (field tail : List U8)
    (selected : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : Sample input width code field tail) (eligible : Eligible code)
    (sized : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      record.data.value = some (.Number (numberOf order field)) ∧
      record.raw_bytes.val = width.dif :: code :: field ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length := by
  let state : DataRecords := ⟨0#usize, input, order⟩
  have start := next_integer input order width code field tail wire eligible sized
  obtain absent | ⟨begin, items, final, elected, run, same, finalOrder, done, _⟩ :=
    ProductionIteratorStd.complete_run ascii block
  · rw [selected] at absent
    cases Result.ok_injective absent
  · rw [selected] at elected
    have equal : state = begin := Option.some.inj (Result.ok_injective elected)
    subst begin
    change next state ⦃ _ ⦄ at start
    cases run with
    | stop returned => simp [returned, spec_ok] at start
    | yield returned rest =>
      rw [returned, spec_ok] at start
      obtain ⟨record, _, pair, number, rawBytes, _⟩ := start
      have equalItem := Option.some.inj (congrArg Prod.fst pair)
      rw [equalItem] at returned
      exact ⟨record, _, final, .yield returned rest, number, rawBytes, same, finalOrder, done⟩

theorem complete_clear_long_integer (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (code : U8) (field tail : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : Sample input width code field tail) (eligible : Eligible code)
    (sized : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      record.data.value = some (.Number (numberOf header.lsb_order field)) ∧
      record.raw_bytes.val = width.dif :: code :: field ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_integer ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input header.lsb_order width code field tail _ wire eligible sized
  rw [selects_records]
  simp [selection, clear]

theorem signed_endian_example :
    signedValue false [0x01#u8, 0xFE#u8] = -511 ∧
    signedValue true [0x01#u8, 0xFE#u8] = 510 := by decide

set_option maxRecDepth 10000 in
theorem binary64_rounding_example :
    let wire := [3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 32#u8, 0#u8]
    signedValue false wire = 9007199254740995 ∧
      (numberOf false wire).toBits = 0x4340000000000002 := by decide

#print axioms signed_range
#print axioms binary64_rounding_example
#print axioms next_integer
#print axioms complete_integer
#print axioms complete_clear_long_integer

end ProductionSignedRecord
