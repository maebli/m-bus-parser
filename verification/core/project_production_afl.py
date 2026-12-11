import hashlib
import sys
from pathlib import Path


def checked_source(path, expected):
    source = path.read_text()
    if hashlib.sha256(source.encode()).hexdigest() != expected:
        raise ValueError(f"Unexpected authentication source {path}")
    return source


def project(product_path, template_path):
    product = checked_source(
        product_path, "c1a80beec32c08a791964cc50544db19b36398adf3bf3da8e329b77a335ca3f0"
    )
    template = checked_source(
        template_path, "1fa1b9a7d38fa880d41db1cd2f106d721cee3c02f0ca7494f0ddd1b82d4900d3"
    )
    marker = "impl<'a> AuthenticationHeader<'a> {"
    product_header = product[: product.index(marker)]
    template_header, methods = template.split(marker)
    if product_header != template_header:
        raise ValueError("Authentication header definitions differ")
    methods = methods.replace(
        "AuthenticationControls::parse(low, high, control)?",
        "AuthenticationControls::parse(low, high, control, transport)?",
    ).replace(
        "fn parse(low: u8, high: u8, control: u8) -> Result<Self, ApplicationLayerError> {\n"
        "        if low != 0 || high & 0xc1 != 0 {",
        """fn parse(low: u8, high: u8, control: u8, transport: &[u8]) -> Result<Self, ApplicationLayerError> {
        if (low != 0 || high & 0xc1 != 0) && !Self::complete_tls_handshake(low, high, transport) {""",
    )
    locator = "    fn mac_length(control: u8)"
    methods = methods.replace(
        locator,
        """    fn complete_tls_handshake(low: u8, high: u8, transport: &[u8]) -> bool {
        if low != 1 || high & 0xc1 != 0 || transport.is_empty() {
            return false;
        }
        match transport[0] {
            0x5f | 0x9f => Self::tls_mode_at(transport, 12),
            0x9e => Self::tls_mode_at(transport, 4),
            _ => false,
        }
    }

    fn tls_mode_at(transport: &[u8], index: usize) -> bool {
        index < transport.len() && transport[index] & 0x1f == 13
    }

"""
        + locator,
    )
    return product_header + marker + methods


if __name__ == "__main__":
    product_path = Path(sys.argv[1])
    template_path = Path(__file__).with_name("afl_template.rs")
    product_path.write_text(project(product_path, template_path))
