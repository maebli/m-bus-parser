from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("fn decrypt_record(")
    end = source.index("\n}", start) + len("\n}")
    body = source[start:end]
    expected = "0ec095401d352ee7ca9df916dc720f01f2ac3e16c322e55e8b2aedfbc8298150"
    if sha256((body + "\n").encode()).hexdigest() != expected:
        raise ValueError("Unexpected Mode 13 per-record AES-GCM wrapper")
    imports = "    use aes_gcm::{AeadInOut, Aes128Gcm, Aes256Gcm, KeyInit, Tag};\n\n"
    split = "    let tag = Tag::try_from(tag).map_err(|_| Mode13Error::InvalidDataLength)?;"
    framing, crypto = body.replace(imports, "", 1).split(split)
    if not crypto.startswith("\n    output.copy_from_slice(ciphertext);\n"):
        raise ValueError("Unexpected Mode 13 ciphertext initialization")
    crypto = crypto.removeprefix("\n    output.copy_from_slice(ciphertext);\n")
    crypto = crypto.replace("((&nonce).into(), &associated_data, output.into(), &tag)",
                            "(nonce.into(), associated_data, output.into(), tag.into())")
    return source[:start] + framing + """    let Ok(tag) = <&[u8; 16]>::try_from(tag) else {
        return Err(Mode13Error::InvalidDataLength);
    };
    output.copy_from_slice(ciphertext);
    proof_open_aes_gcm(session, &nonce, &associated_data, tag, output)
}

fn proof_open_aes_gcm(
    session: &TlsSession<'_>,
    nonce: &[u8; 12],
    associated_data: &[u8; 13],
    tag: &[u8; 16],
    output: &mut [u8],
) -> Result<(), Mode13Error> {
    use aes_gcm::{AeadInOut, Aes128Gcm, Aes256Gcm, KeyInit};

""" + crypto + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
