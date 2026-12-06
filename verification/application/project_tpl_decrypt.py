from hashlib import sha256
from pathlib import Path
import sys


def take(source, name, digest):
    start = source.index("    pub fn " + name + "<")
    end = source.index("\n    }", start) + len("\n    }")
    exact = source[start:end]
    if sha256(exact.encode()).hexdigest() != digest:
        raise ValueError(f"Unexpected {name} source")
    return start, end, exact


def project(source):
    authentication_start = source.index("    pub fn authentication(")
    authentication_end = source.index("\n    }", authentication_start) + len("\n    }")
    authentication = source[authentication_start:authentication_end]
    if sha256(authentication.encode()).hexdigest() != "309151de485d27f2403a347b36ac3221433b301520501d1aa11d08ac40c0f81f":
        raise ValueError("Unexpected authentication selection")
    start, end, bare = take(source, "decrypt_variable_data",
        "726e49df70c3c43da74fba097d6c6529edcbe5af1f95d15ad478b65ada648307")
    begin_context, end_context, context = take(source, "decrypt_variable_data_with_context",
        "6afec6344dfbd61ffc077a45c8f7a3423eba8fa6391ff9a6f7a5544074d288e8")
    bare = bare.replace("        &self,", "        self,").replace(
        "use crate::decryption::{DecryptionError, KeyContext};", "use crate::decryption::DecryptionError;")
    long = bare[bare.index("                if !long_tpl_header.is_encrypted()"):bare.index(
        "\n            }\n            Self::VariableDataStructureWithShortTplHeader")]
    long = long.replace("self.authentication()", "Self::proof_decrypt_authentication(authentication)")
    bare = bare.replace(bare[bare.index("                if !long_tpl_header.is_encrypted()"):bare.index(
        "\n            }\n            Self::VariableDataStructureWithShortTplHeader")],
        "                Self::proof_decrypt_long(long_tpl_header, variable_data_block, authentication, provider, output)")
    bare = bare.replace("                variable_data_block,\n                ..",
        "                variable_data_block,\n                authentication,\n                ..", 1).replace(
        "                payload: variable_data_block,\n                ..",
        "                payload: variable_data_block,\n                authentication,\n                ..", 1)
    context = context.replace("        &self,", "        self,").replace(
        "                variable_data_block,\n                ..",
        "                variable_data_block,\n                authentication,\n                ..", 1).replace(
        "                payload: variable_data_block,\n                ..",
        "                payload: variable_data_block,\n                authentication,\n                ..", 1).replace(
        "self.authentication()", "Self::proof_decrypt_authentication(authentication)")
    long_wildcard = context.index("            Self::VariableDataStructureWithLongTplHeader { .. }")
    fallback = context.index("            _ => Err", long_wildcard)
    context = context[:long_wildcard] + """            Self::VariableDataStructureWithLongTplHeader {
                long_tpl_header, variable_data_block, authentication, ..
            }
            | Self::ApplicationMessage(ApplicationMessage {
                transport_header: TransportHeader::Long(long_tpl_header),
                payload: variable_data_block, authentication, ..
            }) => Self::proof_decrypt_long(long_tpl_header, variable_data_block, authentication, provider, output),
""" + context[fallback:]
    helpers = """

    #[cfg(feature = "decryption-api")]
    fn proof_decrypt_long<K: crate::decryption::KeyProvider>(
        long_tpl_header: LongTplHeader,
        variable_data_block: &'a [u8],
        authentication: Option<&'a [u8]>,
        provider: &K,
        output: &mut [u8],
    ) -> Result<usize, crate::decryption::DecryptionError> {
        use crate::decryption::{DecryptionError, KeyContext};
""" + "\n".join(line[8:] if line.startswith("        ") else line for line in long.split("\n")) + """
    }

    #[cfg(feature = "decryption-api")]
    fn proof_decrypt_authentication(data: Option<&'a [u8]>) -> Option<AuthenticationHeader<'a>> {
        match data {
            Some(data) => match AuthenticationHeader::parse(data) {
                Ok(authentication) => Some(authentication),
                Err(_) => None,
            },
            None => None,
        }
    }
"""
    return source[:start] + bare + source[end:begin_context] + context + helpers + source[end_context:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
