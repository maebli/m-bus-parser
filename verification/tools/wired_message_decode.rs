pub fn proof_wired_message_decode<'a>(
    message: &m_bus_application_layer::application_message::ApplicationMessage<'a>,
) -> Result<
    m_bus_application_layer::application_message::ApplicationPayload<'a>,
    m_bus_core::ApplicationLayerError,
> {
    message.decode()
}
