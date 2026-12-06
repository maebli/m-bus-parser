from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("fn decrypt_aes_cbc_into(")
    end = source.index("\n}", start) + len("\n}")
    body = source[start:end]
    if sha256(body.encode()).hexdigest() != "4d85542c60f6c283a7d0bff53e4f331d68dc10b7a74a1378d52f27a46668ac74":
        raise ValueError("Unexpected AES-CBC wrapper body")
    body = body[:body.index("    let target = output")] + """    let Some(target) = output.get_mut(..data.len()) else {
        return Err(DecryptionError::InvalidDataLength);
    };
    target.copy_from_slice(data);
    let encrypted_len = data.len() / 16 * 16;
    if encrypted_len != 0 {
        match proof_aes_cbc_blocks(key, iv, &mut target[..encrypted_len]) {
            Ok(()) => (),
            Err(error) => return Err(error),
        }
    }
    Ok(data.len())
}

#[cfg(any(feature = "decryption-mode-5", feature = "decryption-mode-7"))]
fn proof_aes_cbc_blocks(key: &[u8], iv: &[u8], target: &mut [u8]) -> Result<(), DecryptionError> {
    let decryptor = Decryptor::<Aes128Dec>::new_from_slices(key, iv)
        .map_err(|_| DecryptionError::InvalidKeyLength)?;
    decryptor
        .decrypt_padded::<cipher::block_padding::NoPadding>(target)
        .map_err(|_| DecryptionError::DecryptionFailed)?;
    Ok(())
}"""
    return source[:start] + body + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
