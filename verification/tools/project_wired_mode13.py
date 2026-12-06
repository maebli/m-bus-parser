import sys
from pathlib import Path

path = Path(sys.argv[1])
source = path.read_text()
anchor = "pub use m_bus_application_layer as user_data;"
if source.count(anchor) != 1 or "proof_call_mode13_payload" in source:
    raise ValueError("Unexpected production root application export")

path.write_text(source + """
pub fn proof_call_mode13_payload<'a>(
    block: user_data::UserDataBlock<'a>,
) -> Result<Option<decryption::mode13::Mode13Payload<'a>>, decryption::mode13::Mode13Error> {
    block.mode13_payload()
}

pub fn proof_call_mode13_decrypt(
    payload: decryption::mode13::Mode13Payload<'_>,
    session: &decryption::mode13::TlsSession<'_>,
    output: &mut [u8],
) -> Result<usize, decryption::mode13::Mode13Error> {
    payload.decrypt_into(session, output)
}
""")
