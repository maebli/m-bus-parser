from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    if sha256(source.encode()).hexdigest() != "d6b866c7a7277f0a6da6c2f5de03f51049ee14de74d2bd6ebf5bc1818cc70326":
        raise ValueError("Unexpected Mode 10 worker")
    start = source.index("        if self.context.security_mode")
    finish = source.index("        let identification", start)
    middle = source[start:finish]
    middle = middle.replace("""        let [extension_low, extension_high, ..] = self.data else {
            return Err(DecryptionError::InvalidDataLength);
        };
        let extension = u16::from_le_bytes([*extension_low, *extension_high]);""", """        if self.data.len() < 2 {
            return Err(DecryptionError::InvalidDataLength);
        }
        let extension = u16::from_le_bytes([self.data[0], self.data[1]]);""")
    middle = middle.replace("""        let (authenticated_extension, remaining) = self
            .data
            .split_at_checked(extension_len)
            .ok_or(DecryptionError::InvalidDataLength)?;
        let [counter0, counter1, counter2, counter3, remaining @ ..] = remaining else {
            return Err(DecryptionError::InvalidDataLength);
        };
        let counter = [*counter0, *counter1, *counter2, *counter3];
        let payload_len = remaining
            .len()
            .checked_sub(8)
            .ok_or(DecryptionError::InvalidDataLength)?;""", """        if self.data.len() < extension_len {
            return Err(DecryptionError::InvalidDataLength);
        }
        let (authenticated_extension, remaining) = self.data.split_at(extension_len);
        if remaining.len() < 4 {
            return Err(DecryptionError::InvalidDataLength);
        }
        let counter = [remaining[0], remaining[1], remaining[2], remaining[3]];
        let remaining = &remaining[4..];
        let Some(payload_len) = remaining.len().checked_sub(8) else {
            return Err(DecryptionError::InvalidDataLength);
        };""")
    middle = middle.replace("""        let (ciphertext, cleartext) = data
            .split_at_checked(encrypted_len)
            .ok_or(DecryptionError::InvalidDataLength)?;""", """        if data.len() < encrypted_len {
            return Err(DecryptionError::InvalidDataLength);
        }
        let (ciphertext, cleartext) = data.split_at(encrypted_len);""")
    middle = middle.replace("let extension_len = if extension & 0x0040 != 0 { 3 } else { 2 };",
                            "let extension_len = proof_extension_len(extension);")
    middle = middle.replace("""        let encrypted_len = match self.configuration.mode_specific_lower() {
            0xff => payload_len,
            length => usize::from(length),
        };""", """        let encrypted_len = proof_encrypted_len(self.configuration, payload_len);""")
    if "?" in middle or " @ .." in middle:
        raise ValueError("Unexpected Mode 10 preflight operation")
    split_segments = middle.index("        if self.data.len() < extension_len")
    segmented = middle[split_segments:]
    middle = middle[:split_segments]
    tail = source[finish:]
    tail = tail.removeprefix("""        let identification = decimal_to_bcd(self.context.identification_number);
        let key = provider.get_key(&self.context)?;
""")
    fields = "authenticated_extension, counter, data, tag, cleartext, extension_len, payload_len, encrypted_len"
    return source[:start] + """        let prepared = match self.proof_prepare() {
            Ok(prepared) => prepared,
            Err(error) => return Err(error),
        };
        let identification = decimal_to_bcd(self.context.identification_number);
        let key = match provider.get_key(&self.context) {
            Ok(key) => key,
            Err(error) => return Err(error),
        };
        self.proof_finish(prepared, identification, key, output)
    }

    fn proof_prepare(&self) -> Result<ProofMode10<'_>, DecryptionError> {
""" + middle + """        self.proof_segments(extension_len)
    }

    fn proof_segments(&self, extension_len: usize) -> Result<ProofMode10<'_>, DecryptionError> {
""" + segmented + f"""        Ok(ProofMode10 {{ {fields} }})
    }}

    fn proof_finish(
        &self,
        prepared: ProofMode10<'_>,
        identification: [u8; 4],
        key: &[u8],
        output: &mut [u8],
    ) -> Result<usize, DecryptionError> {{
        let ProofMode10 {{ {fields} }} = prepared;
""" + tail + """

fn proof_extension_len(extension: u16) -> usize {
    if extension & 0x0040 != 0 { 3 } else { 2 }
}

fn proof_encrypted_len(configuration: ConfigurationField, payload_len: usize) -> usize {
    match configuration.mode_specific_lower() {
        0xff => payload_len,
        length => usize::from(length),
    }
}

struct ProofMode10<'a> {
    authenticated_extension: &'a [u8],
    counter: [u8; 4],
    data: &'a [u8],
    tag: &'a [u8],
    cleartext: &'a [u8],
    extension_len: usize,
    payload_len: usize,
    encrypted_len: usize,
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
