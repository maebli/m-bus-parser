from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    iterator = """        let (record, rest) = parse_record(self.remaining).ok()?;
        self.remaining = rest;
        Some(record)"""
    if source.count(iterator) != 1:
        raise ValueError("Unexpected TLS record iterator")
    start = source.index("    pub fn decrypt_into(")
    end = source.index("\n    }\n}", start) + len("\n    }")
    definition = source[start:end]
    if sha256(definition.encode()).hexdigest() != "2438f7baa9f67b5af4a91f671403cd10b64a73b633616d86f03de40ad92a7d34":
        raise ValueError("Unexpected Mode13Payload::decrypt_into body")
    prefix = definition[:definition.index("        let mut total = 0usize;")]
    decrypt_loop = definition[definition.index("        let mut offset = 0;"):]
    return source[:start] + prefix + """        let (total, count) = proof_measure(self.records, 0, 0)?;
        if session.sequence_number.checked_add(count - 1).is_none() {
            return Err(Mode13Error::SequenceNumberOverflow);
        }
        let Some(target) = output.get_mut(..total) else {
            return Err(Mode13Error::InvalidDataLength);
        };
        self.proof_decrypt_records(session, target, total)
    }

    fn proof_decrypt_records(
        &self,
        session: &TlsSession<'_>,
        target: &mut [u8],
        total: usize,
    ) -> Result<usize, Mode13Error> {
""" + decrypt_loop + """
}

fn proof_measure(remaining: &[u8], total: usize, count: u64) -> Result<(usize, u64), Mode13Error> {
    match parse_record(remaining) {
        Err(_) => Ok((total, count)),
        Ok((record, rest)) => {
            if record.content_type != TlsContentType::ApplicationData {
                return Err(Mode13Error::NotApplicationData);
            }
            let Some(length) = record.payload.len().checked_sub(24) else {
                return Err(Mode13Error::InvalidDataLength);
            };
            if length > 16_384 {
                return Err(Mode13Error::InvalidDataLength);
            }
            let Some(total) = total.checked_add(length) else {
                return Err(Mode13Error::InvalidDataLength);
            };
            let Some(count) = count.checked_add(1) else {
                return Err(Mode13Error::SequenceNumberOverflow);
            };
            proof_measure(rest, total, count)
        }
    }
""" + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
