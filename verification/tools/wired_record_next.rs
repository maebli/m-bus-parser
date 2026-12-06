pub fn proof_wired_record_next<'a>(
    records: &mut m_bus_application_layer::DataRecords<'a>,
) -> Option<Result<m_bus_application_layer::DataRecord<'a>, m_bus_application_layer::DataRecordError>>
{
    records.next()
}
