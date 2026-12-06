import ProductionRecordStepsProof

open Aeneas Aeneas.Std Result m_bus_application_layer

namespace ProductionRecordIterator

theorem plain_constructor (data : Slice U8) :
    parse_data_records data = ok { offset := 0#usize, data, msb_first := false } := rfl

theorem header_constructor (data : Slice U8) (header : LongTplHeader) :
    parse_data_records_with_header data header =
      ok { offset := 0#usize, data, msb_first := header.lsb_order } := rfl

theorem header_value_only (data : Slice U8) (first second : LongTplHeader)
    (sameOrder : first.lsb_order = second.lsb_order) :
    parse_data_records_with_header data first = parse_data_records_with_header data second := by
  rw [header_constructor, header_constructor, sameOrder]

#print axioms plain_constructor
#print axioms header_constructor
#print axioms header_value_only
#print axioms next_return_bounds

end ProductionRecordIterator
