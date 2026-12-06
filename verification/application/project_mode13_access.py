import hashlib
import sys
from pathlib import Path


def region(source, anchor, digest):
    if source.count(anchor) != 1:
        raise ValueError("Unexpected Mode 13 transport declaration")
    start = source.index(anchor)
    end = source.index("\n    }", start) + len("\n    }")
    body = source[start:end]
    if hashlib.sha256(body.encode()).hexdigest() != digest:
        raise ValueError("Unexpected Mode 13 transport implementation")
    return start, end, body


def project(source):
    region(source, "pub fn transport_payload(", "54ed6a4ed628e5959d3cd249cb895965a7ae8af7f59d5da0e7c3f03802a9a95b")
    start, end, body = region(source, "pub fn mode13_payload(", "f72b3f3f066c437c65b63ae47cad4eb7002d4bd1f8f493d53a46df4b0e9b4c2b")
    body = body.replace("&self,", "self,").replace("self.transport_payload()", "self.proof_mode13_transport()")
    return source[:start] + body + """

    #[cfg(feature = "decryption-mode-13")]
    fn proof_mode13_transport(self) -> Option<(ShortTplHeader, &'a [u8])> {
        match self {
            Self::VariableDataStructureWithLongTplHeader {
                long_tpl_header,
                variable_data_block,
                ..
            } => Some((long_tpl_header.short_tpl_header, variable_data_block)),
            Self::VariableDataStructureWithShortTplHeader {
                short_tpl_header,
                variable_data_block,
                ..
            } => Some((short_tpl_header, variable_data_block)),
            Self::ApplicationMessage(message) => match message.transport_header {
                TransportHeader::None => None,
                TransportHeader::Short(header) => Some((header, message.payload)),
                TransportHeader::Long(header) => Some((header.short_tpl_header, message.payload)),
            },
            _ => None,
        }
    }""" + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    options = sys.argv[2:]
    if options not in ([], ["--with-decryption"]):
        raise ValueError("Unexpected Mode 13 access projection option")
    source = project(path.read_text())
    if options:
        source += """

pub fn proof_mode13_decrypt(
    payload: crate::decryption::mode13::Mode13Payload<'_>,
    session: &crate::decryption::mode13::TlsSession<'_>,
    output: &mut [u8],
) -> Result<usize, crate::decryption::mode13::Mode13Error> {
    payload.decrypt_into(session, output)
}
"""
    path.write_text(source)
