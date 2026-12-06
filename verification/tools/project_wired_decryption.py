import sys
from pathlib import Path

path = Path(sys.argv[1])
source = path.read_text()
anchor = "pub use m_bus_application_layer as user_data;"
if source.count(anchor) != 1 or "proof_call_decrypt_variable_data" in source:
    raise ValueError("Unexpected production root application export")

path.write_text(source + """
pub fn proof_call_decrypt_variable_data<K: decryption::KeyProvider>(
    block: user_data::UserDataBlock<'_>,
    provider: &K,
    output: &mut [u8],
) -> Result<usize, decryption::DecryptionError> {
    block.decrypt_variable_data(provider, output)
}

pub fn proof_call_decrypt_variable_data_with_context<K: decryption::KeyProvider>(
    block: user_data::UserDataBlock<'_>,
    provider: &K,
    manufacturer: m_bus_core::ManufacturerCode,
    identification_number: u32,
    version: u8,
    device_type: DeviceType,
    output: &mut [u8],
) -> Result<usize, decryption::DecryptionError> {
    block.decrypt_variable_data_with_context(
        provider, manufacturer, identification_number, version, device_type, output,
    )
}
""")
