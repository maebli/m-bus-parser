from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("    fn proof_finish_encrypted(")
    end = source.index("\n    }", start) + len("\n    }")
    definition = source[start:end]
    if sha256(definition.encode()).hexdigest() != "af9c3bc696aacb07d6416bb3b8a4c40e9b49636aa311a9d99e905be7e9f03add":
        raise ValueError("Unexpected Mode 7 encrypted completion")
    definition = definition.replace("let encryption_key = super::afl::ephemeral_key(", "let encryption_key = match super::afl::ephemeral_key(").replace("""        )?;
        target.copy_from_slice(data);
        decrypt_aes_cbc_into(""", """        ) {
            Ok(key) => key,
            Err(error) => return Err(error),
        };
        target.copy_from_slice(data);
        if let Err(error) = decrypt_aes_cbc_into(""").replace("""        )?;
        if !target.starts_with(&[0x2f, 0x2f]) {""", """        ) {
            return Err(error);
        }
        if target.len() < 2 || target[0] != 0x2f || target[1] != 0x2f {""")
    definition = definition.replace("!(1..=16).contains(&padding)", "padding < 1 || padding > 16")
    definition = definition.replace("""!target[encrypted_length - padding..encrypted_length]
                    .iter()
                    .all(|byte| usize::from(*byte) == padding)""", """!proof_padding(&target[encrypted_length - padding..encrypted_length], padding as u8)""")
    definition = definition.replace("target.copy_within(2..encrypted_length - padding_length, 0);",
                                    "proof_copy_left(target, 2, encrypted_length - padding_length, 0);").replace(
        """target.copy_within(
            encrypted_length..data.len(),""", """proof_copy_left(
            target, encrypted_length, data.len(),""")
    check = definition.index("        if target.len() < 2")
    checks = definition[check:].replace("data.len()", "data_length")
    boundary = checks.index("        proof_copy_left(")
    validate = checks[:boundary]
    validate = validate.replace("            target.fill(0);\n            return Err(DecryptionError::DecryptionFailed);",
                                "            return None;")
    validate = validate.replace("                target.fill(0);\n                return Err(DecryptionError::DecryptionFailed);",
                                "                return None;")
    if ".fill(" in validate or "Err(" in validate:
        raise ValueError("Unexpected Mode 7 validation failure")
    compact = checks[boundary:]
    definition = definition[:check] + """        self.proof_finish_plain(data.len(), encrypted_length, target)
    }

    fn proof_finish_plain(
        &self,
        data_length: usize,
        encrypted_length: usize,
        target: &mut [u8],
    ) -> Result<usize, DecryptionError> {
        let Some(padding_length) = self.proof_validate_plain(encrypted_length, target) else {
            target.fill(0);
            return Err(DecryptionError::DecryptionFailed);
        };
""" + compact + """

    fn proof_validate_plain(&self, encrypted_length: usize, target: &[u8]) -> Option<usize> {
""" + validate + """        Some(padding_length)
    }"""
    return source[:start] + definition + source[end:] + """

fn proof_padding(data: &[u8], padding: u8) -> bool {
    data.is_empty() || (data[0] == padding && proof_padding(&data[1..], padding))
}

fn proof_copy_left(target: &mut [u8], start: usize, end: usize, dest: usize) {
    assert!(start <= end && end <= target.len() && dest <= start);
    if start < end {
        target[dest] = target[start];
        proof_copy_left(target, start + 1, end, dest + 1);
    }
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
