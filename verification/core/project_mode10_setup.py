from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("    fn proof_setup(")
    end = source.index("\n    }", start) + len("\n    }")
    setup = source[start:end]
    if sha256(setup.encode()).hexdigest() != '0e9ef006b83c950ba20763d7cdd063e6ff2268f2dda69d27a79cd92579c0161c':
        raise ValueError("Unexpected Mode 10 cryptographic setup")
    setup = setup[:setup.index("        let mut derivation")] + """        let derivation = [
            if self.from_meter { 0x00 } else { 0x10 },
            counter[0], counter[1], counter[2], counter[3],
            identification[0], identification[1], identification[2], identification[3],
            7, 7, 7, 7, 7, 7, 7,
        ];
        let session_key = match proof_cmac(key, derivation) {
            Ok(session_key) => session_key,
            Err(error) => return Err(error),
        };
        let manufacturer = self.context.manufacturer.to_id().to_le_bytes();
        let nonce = [
            manufacturer[0], manufacturer[1],
            identification[0], identification[1], identification[2], identification[3],
            self.context.version, self.context.device_type.into(), 0,
            counter[3], counter[2], counter[1], counter[0],
        ];
        let configuration = self.configuration.raw().to_le_bytes();
        let mut associated_data = [0u8; 263];
        associated_data[..5].copy_from_slice(&[
            self.control_information,
            self.context.access_number,
            self.status,
            configuration[0],
            configuration[1],
        ]);
        let header_len = 5 + *extension_len;
        associated_data[5..header_len].copy_from_slice(authenticated_extension);
        let associated_data_len = header_len + cleartext.len();
        associated_data[header_len..associated_data_len].copy_from_slice(cleartext);
        if tag.len() != 8 { return Err(DecryptionError::InvalidDataLength); }
        let tag = [tag[0], tag[1], tag[2], tag[3], tag[4], tag[5], tag[6], tag[7]];
        Ok(ProofMode10Cipher { session_key, nonce, associated_data, associated_data_len, tag })
    }"""
    external = source.index("\nstruct ProofMode10Cipher {", end)
    if sha256(source[external:].encode()).hexdigest() != '73cf8892f8c2b1b3e03ade314b472c67469499d86c4cc2877761c6c58b627306':
        raise ValueError("Unexpected Mode 10 CCM call")
    return source[:start] + setup + source[end:external] + """
struct ProofMode10Cipher {
    session_key: [u8; 16],
    nonce: [u8; 13],
    associated_data: [u8; 263],
    associated_data_len: usize,
    tag: [u8; 8],
}

fn proof_cmac(key: &[u8], derivation: [u8; 16]) -> Result<[u8; 16], DecryptionError> {
    let mut mac =
        Cmac::<Aes128>::new_from_slice(key).map_err(|_| DecryptionError::InvalidKeyLength)?;
    mac.update(&derivation);
    Ok(mac.finalize().into_bytes().into())
}

fn proof_ccm_open(setup: &ProofMode10Cipher, target: &mut [u8]) -> bool {
    proof_aes_ccm_open(
        &setup.session_key,
        &setup.nonce,
        &setup.associated_data[..setup.associated_data_len],
        target,
        &setup.tag,
    )
}

fn proof_aes_ccm_open(
    session_key: &[u8; 16],
    nonce: &[u8; 13],
    associated_data: &[u8],
    target: &mut [u8],
    tag: &[u8; 8],
) -> bool {
    let cipher = Aes128Ccm::new(session_key.into());
    let tag: &Tag<U8> = tag.into();
    cipher.decrypt_inout_detached(
        nonce.into(),
        associated_data,
        target.into(),
        tag,
    ).is_ok()
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
