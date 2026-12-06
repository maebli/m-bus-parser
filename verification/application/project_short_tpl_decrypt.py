from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("    fn decrypt_payload<")
    end = source.index("\n    }", start) + len("\n    }")
    body = source[start:end]
    if sha256(body.encode()).hexdigest() != "d10f18341c9fe01cd8cb4f44ffc479187ac5fdc56c6f809300230e22a3d90665":
        raise ValueError("Unexpected short transport decryption dispatcher")
    first = body.index("            use crate::decryption::DecryptionError::InvalidDataLength;")
    last = body.index("            return Ok(data.len());", first) + len("            return Ok(data.len());")
    helper_body = "\n".join(line[4:] for line in body[first:last].splitlines())
    helper_body = helper_body.replace("""        let (ciphertext, plaintext) = data
            .split_at_checked(encrypted_len)
            .ok_or(InvalidDataLength)?;
        let target = output.get_mut(..data.len()).ok_or(InvalidDataLength)?;""", """        if encrypted_len > data.len() {
            return Err(InvalidDataLength);
        }
        let (ciphertext, plaintext) = data.split_at(encrypted_len);
        let Some(target) = output.get_mut(..data.len()) else {
            return Err(InvalidDataLength);
        };""").replace(
        "        EncryptedPayload::new(ciphertext, context).decrypt_into(provider, encrypted_target)?;",
        """        if let Err(error) = EncryptedPayload::new(ciphertext, context).decrypt_into(provider, encrypted_target) {
            return Err(error);
        }""").replace("        return Ok(data.len());", "        Ok(data.len())")
    if ".split_at_checked(" in helper_body or "?" in helper_body:
        raise ValueError("Unexpected Mode 5 length or result operation")
    return source[:start] + body[:first] + """            return self.proof_decrypt_mode5(data, context, provider, output);""" + body[last:] + """

    #[cfg(feature = "decryption-mode-5")]
    fn proof_decrypt_mode5<K: crate::decryption::KeyProvider>(
        &self,
        data: &[u8],
        context: crate::decryption::KeyContext,
        provider: &K,
        output: &mut [u8],
    ) -> Result<usize, crate::decryption::DecryptionError> {
        use crate::decryption::EncryptedPayload;
""" + helper_body + """
    }""" + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
