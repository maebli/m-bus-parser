
pub fn proof_wired_unsigned_integer_value(
    record: &m_bus_application_layer::data_record::DataRecord<'_>,
    msb_first: bool,
) -> Option<u64> {
    record.unsigned_integer_value(msb_first)
}
