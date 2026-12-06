from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("    fn proof_finish(")
    end = source.index("\n    }", start) + len("\n    }")
    definition = source[start:end]
    if sha256(definition.encode()).hexdigest() != "dc96ef9bb53041d8397d0f4179e6395705620891a79e92ed4279ff16928d55d8":
        raise ValueError("Unexpected Mode 10 completion body")
    setup = definition[definition.index("        let mut derivation"):definition.index("        let target = output")]
    setup = setup.replace("        let header_len = 5 + extension_len;", "        let header_len = 5 + *extension_len;")
    setup = setup.replace("Tag::<U8>::try_from(tag)", "Tag::<U8>::try_from(*tag)")
    setup = setup.replace("copy_from_slice(&counter)", "copy_from_slice(counter)")
    setup = setup.replace("from_le_bytes(counter)", "from_le_bytes(*counter)")
    prefix = definition[:definition.index("        let ProofMode10")]
    replacement = prefix + """        let setup = match self.proof_setup(&prepared, identification, key) {
            Ok(setup) => setup,
            Err(error) => return Err(error),
        };
        let Some(target) = output.get_mut(..prepared.payload_len) else {
            return Err(DecryptionError::InvalidDataLength);
        };
        target.copy_from_slice(prepared.data);
        if !proof_ccm_open(&setup, &mut target[..prepared.encrypted_len]) {
            target.fill(0);
            return Err(DecryptionError::AuthenticationFailed);
        }
        Ok(prepared.payload_len)
    }

    fn proof_setup(
        &self,
        prepared: &ProofMode10<'_>,
        identification: [u8; 4],
        key: &[u8],
    ) -> Result<ProofMode10Cipher, DecryptionError> {
        let ProofMode10 { authenticated_extension, counter, tag, cleartext, extension_len, .. } = prepared;
""" + setup + """        Ok(ProofMode10Cipher { cipher, nonce, associated_data, associated_data_len, tag })
    }"""
    return source[:start] + replacement + source[end:] + """

struct ProofMode10Cipher {
    cipher: Aes128Ccm,
    nonce: [u8; 13],
    associated_data: [u8; 263],
    associated_data_len: usize,
    tag: Tag<U8>,
}

fn proof_ccm_open(setup: &ProofMode10Cipher, target: &mut [u8]) -> bool {
    setup.cipher.decrypt_inout_detached(
        (&setup.nonce).into(),
        &setup.associated_data[..setup.associated_data_len],
        target.into(),
        &setup.tag,
    ).is_ok()
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
