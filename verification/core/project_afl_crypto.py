from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    if sha256(source.encode()).hexdigest() != "31171dd10d33caae6136f34be46d346325d299e7ab4dbaaa55db8e8b3a3e2838":
        raise ValueError("Unexpected AFL cryptographic framing")
    start = source.index("    let mut derivation")
    end = source.index("\n}", start)
    source = source[:start] + """    let counter = counter.to_le_bytes();
    let identification = decimal_to_bcd(identification_number);
    let derivation = [
        constant, counter[0], counter[1], counter[2], counter[3],
        identification[0], identification[1], identification[2], identification[3],
        7, 7, 7, 7, 7, 7, 7,
    ];
    proof_aes_cmac_derive(key, derivation)
}

fn proof_aes_cmac_derive(key: &[u8], derivation: [u8; 16]) -> Result<[u8; 16], DecryptionError> {
    let mut kdf =
        Cmac::<Aes128>::new_from_slice(key).map_err(|_| DecryptionError::InvalidKeyLength)?;
    kdf.update(&derivation);
    Ok(kdf.finalize().into_bytes().into())""" + source[end:]
    start = source.index("    let derived = ephemeral_key(")
    return source[:start] + """    let derived = match ephemeral_key(
        key,
        if from_meter { 1 } else { 0x11 },
        authentication.message_counter,
        identification_number,
    ) {
        Ok(derived) => derived,
        Err(error) => return Err(error),
    };
    let counter = authentication.message_counter.to_le_bytes();
    match authentication.message_length {
        Some(length) => proof_aes_cmac_verify(
            derived, [authentication.message_control], counter, Some(length.to_le_bytes()),
            authentication.transport, authentication.mac,
        ),
        None => proof_aes_cmac_verify(
            derived, [authentication.message_control], counter, None,
            authentication.transport, authentication.mac,
        ),
    }
}

fn proof_aes_cmac_verify(
    key: [u8; 16],
    message_control: [u8; 1],
    counter: [u8; 4],
    length: Option<[u8; 2]>,
    transport: &[u8],
    tag: &[u8],
) -> Result<(), DecryptionError> {
    let mut mac =
        Cmac::<Aes128>::new_from_slice(&key).map_err(|_| DecryptionError::InvalidKeyLength)?;
    mac.update(&message_control);
    mac.update(&counter);
    if let Some(length) = length {
        mac.update(&length);
    }
    mac.update(transport);
    mac.verify_truncated_left(tag)
        .map_err(|_| DecryptionError::AuthenticationFailed)
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
