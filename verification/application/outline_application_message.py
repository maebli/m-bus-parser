import hashlib
import sys
from pathlib import Path


def outline(source):
    if hashlib.sha256(source.encode()).hexdigest() != "ad2b68383d6cb641e391e88cfc5275c24e93874d04fd6bc16955d3523bc1256c":
        raise ValueError("Unexpected production application message source")
    source = source.replace(
        "self.short_header()\n            .is_some_and(ShortTplHeader::is_encrypted)",
        "match self.short_header() { Some(header) => header.is_encrypted(), None => false }",
    )
    start = source.index("        use ApplicationProtocol as P;", source.index("pub(crate) fn parse("))
    end = source.index("        let header_bytes", start)
    table = source[start:end].replace("let (protocol, header_size) = match control", "let route = match control")
    table = table[:table.rindex("        };")] + "        };\n        Ok(route)\n"
    source = source[:start] + "        let (protocol, header_size) = Self::proof_message_route(control, data)?;\n" + source[end:]
    start = source.index("        let transport_header = match header_size")
    end = source.index("        let message = Self", start)
    header = source[start:end].replace("let transport_header = match header_size", "let header = match header_size")
    header = header.replace("ShortTplHeader::parse(header_bytes, control_information)", "Self::proof_message_short_header(header_bytes, control_information)")
    header = header.replace("LongTplHeader::parse(\n                header_bytes,\n                false,\n                control_information,\n            )", "Self::proof_message_long_header(header_bytes, control_information)")
    header += "        Ok(header)\n"
    source = source[:start] + "        let transport_header = Self::proof_message_header(header_size, header_bytes, control_information)?;\n" + source[end:]
    source = source.replace(
        "        if !message.transport_header.is_encrypted() {\n            message.decode()?;\n        }\n        Ok(message)",
        "        Self::proof_accept_message(message)",
    )
    start = source.index("        use ApplicationPayload as V;", source.index("pub fn decode_payload"))
    end = source.index("        match self.protocol", start)
    source = source[:start] + """        if self.proof_requires_verification() {
            let payload = payload.strip_prefix(&[0x2F, 0x2F]).ok_or(
                ApplicationLayerError::InvalidPayload { field: "decryption verification" }
            )?;
            return Self::proof_message_payload(self.protocol, payload);
        }
        Self::proof_message_payload(self.protocol, payload)
    }

    fn proof_requires_verification(&self) -> bool {
        match self.transport_header.short_header() {
            Some(header) => header.is_encrypted() && matches!(
                header.configuration_field.security_mode(),
                m_bus_core::SecurityMode::AesCbc128IvNonZero
            ),
            None => false,
        }
    }

    fn proof_message_payload<'b>(
        protocol: ApplicationProtocol,
        payload: &'b [u8],
    ) -> Result<ApplicationPayload<'b>, ApplicationLayerError> {
        use ApplicationPayload as V;
        use ApplicationProtocol as P;
""" + source[end:]
    start = source.index("    fn proof_message_payload")
    end = source.index("\n}\n\npub fn parse_sitp", start)
    payload = source[start:end].replace("self.protocol", "protocol")
    payload = payload.replace("FormatFrame::parse(payload).map(V::Format)", "Self::proof_format_payload(payload)")
    payload = payload.replace("payload.first().copied()", "Self::proof_payload_head(payload)")
    payload = payload.replace("payload.get(1..).unwrap_or_default()", "payload.get(1..).unwrap_or(&[])")
    payload = payload.replace("CompactFrame::parse(payload).map(V::Compact)", "Self::proof_compact_payload(payload)")
    return source[:start] + payload + """

    fn proof_payload_head(payload: &[u8]) -> Option<u8> {
        match payload.first() {
            Some(byte) => Some(*byte),
            None => None,
        }
    }

    fn proof_accept_message(message: Self) -> Result<Self, ApplicationLayerError> {
        if message.transport_header.is_encrypted() {
            return Ok(message);
        }
        match Self::proof_message_payload(message.protocol, message.payload) {
            Ok(_) => Ok(message),
            Err(error) => Err(error),
        }
    }

    fn proof_format_payload(payload: &[u8]) -> Result<ApplicationPayload<'_>, ApplicationLayerError> {
        FormatFrame::parse(payload).map(ApplicationPayload::Format)
    }

    fn proof_compact_payload(payload: &[u8]) -> Result<ApplicationPayload<'_>, ApplicationLayerError> {
        CompactFrame::parse(payload).map(ApplicationPayload::Compact)
    }

    fn proof_message_short_header(data: &[u8], control: u8) -> Result<ShortTplHeader, ApplicationLayerError> {
        ShortTplHeader::parse(data, control)
    }

    fn proof_message_long_header(data: &[u8], control: u8) -> Result<LongTplHeader, ApplicationLayerError> {
        LongTplHeader::parse(data, false, control)
    }

    fn proof_message_route(
        control: ControlInformation,
        data: &[u8],
    ) -> Result<(ApplicationProtocol, usize), ApplicationLayerError> {
""" + table + """    }

    fn proof_message_header(
        header_size: usize,
        header_bytes: &[u8],
        control_information: u8,
    ) -> Result<TransportHeader, ApplicationLayerError> {
""" + header + "    }" + source[end:]


def outline_dispatch(source):
    wrapper = (
        "        ApplicationMessage::parse(control_information, data)\n"
        "            .map(UserDataBlock::ApplicationMessage)"
    )
    if source.count(wrapper) != 1:
        raise ValueError("Unexpected production application-message wrapper")
    return source.replace(wrapper, """        match ApplicationMessage::parse(control_information, data) {
            Ok(message) => Ok(UserDataBlock::ApplicationMessage(message)),
            Err(error) => Err(error),
        }""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
    if len(sys.argv) == 3:
        dispatcher = Path(sys.argv[2])
        dispatcher.write_text(outline_dispatch(dispatcher.read_text()))
