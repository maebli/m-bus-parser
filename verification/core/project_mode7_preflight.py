from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    if sha256(source.encode()).hexdigest() != "1a4a4953d60d6cebe362caa393658ceedc8634a02d1561d1945536ecebdcf68e":
        raise ValueError("Unexpected Mode 7 worker")
    source = source.replace("!self.authentication.transport.ends_with(self.data)",
                            "!proof_suffix(self.authentication.transport, self.data)")
    source = source.replace("""        let [extension, rest @ ..] = self.data else {
            return Err(DecryptionError::InvalidDataLength);
        };""", """        if self.data.is_empty() {
            return Err(DecryptionError::InvalidDataLength);
        }
        let extension = self.data[0];
        let rest = &self.data[1..];""").replace("""            let [version, rest @ ..] = rest else {
                return Err(DecryptionError::InvalidDataLength);
            };
            (*version, rest)""", """            if rest.is_empty() {
                return Err(DecryptionError::InvalidDataLength);
            }
            (rest[0], &rest[1..])""")
    before = source.index("        if self\n            .authentication\n            .key_information")
    end = source.index("        let encrypted_length", before)
    source = source[:before] + """        if let Some(information) = self.authentication.key_information {
            if information as u8 != extension & 0x3f
                || (extension & 0x40 != 0 && information >> 8 != u16::from(version))
            {
                return Err(DecryptionError::UnsupportedConfiguration);
            }
        }
""" + source[end:]
    first = source.index("        let encrypted_length")
    end = source.index("        let target", first)
    length_body = source[first:end].replace("self.configuration", "configuration").replace("data.len()", "payload")
    source = source[:first] + """        let encrypted_length = match proof_encrypted_length(self.configuration, data.len()) {
            Ok(length) => length,
            Err(error) => return Err(error),
        };
""" + source[end:]
    source = source.replace("""        let target = output
            .get_mut(..data.len())
            .ok_or(DecryptionError::InvalidDataLength)?;
        let key = provider.get_key(&self.context)?;""", """        let Some(target) = output.get_mut(..data.len()) else {
            return Err(DecryptionError::InvalidDataLength);
        };
        let key = match provider.get_key(&self.context) {
            Ok(key) => key,
            Err(error) => return Err(error),
        };""")
    source = source.replace("""        let mac_length = match self.authentication.message_control & 0x0f {
            5 => 8,
            6 => 12,
            7 => 16,
            _ => return Err(DecryptionError::UnsupportedConfiguration),
        };""", """        let Some(mac_length) = proof_mac_width(self.authentication.message_control) else {
            return Err(DecryptionError::UnsupportedConfiguration);
        };""")
    first = source.index("        let Some(mac_length)")
    end = source.index("        let Some(target)", first)
    prepare = source[first:end]
    source = source[:first] + """        let (data, encrypted_length) = match self.proof_prepare() {
            Ok(prepared) => prepared,
            Err(error) => return Err(error),
        };
""" + source[end:]
    cipher = source.index("        let encryption_key")
    return source[:cipher] + """        self.proof_finish_encrypted(key, data, encrypted_length, target)
    }

    fn proof_prepare(&self) -> Result<(&[u8], usize), DecryptionError> {
""" + prepare + """        Ok((data, encrypted_length))
    }

    fn proof_finish_encrypted(
        &self,
        key: &[u8],
        data: &[u8],
        encrypted_length: usize,
        target: &mut [u8],
    ) -> Result<usize, DecryptionError> {
""" + source[cipher:] + """

fn proof_mac_width(control: u8) -> Option<usize> {
    match control & 0x0f {
        5 => Some(8),
        6 => Some(12),
        7 => Some(16),
        _ => None,
    }
}

fn proof_encrypted_length(configuration: ConfigurationField, payload: usize) -> Result<usize, DecryptionError> {
""" + "\n".join(line[4:] if line.startswith("    ") else line for line in length_body.rstrip().split("\n")) + """
    Ok(encrypted_length)
}

fn proof_suffix(transport: &[u8], data: &[u8]) -> bool {
    if data.len() > transport.len() {
        return false;
    }
    proof_same_bytes(&transport[transport.len() - data.len()..], data)
}

fn proof_same_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.is_empty() || right.is_empty() {
        return left.len() == right.len();
    }
    left[0] == right[0] && proof_same_bytes(&left[1..], &right[1..])
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
