from pathlib import Path
import sys


def project(source):
    before = """        let mut offset = 0;
        for (index, record) in self.records().enumerate() {
            let length = record.payload.len() - 24;
            let result = decrypt_record(
                &record,
                session,
                session.sequence_number + index as u64,
                &mut target[offset..offset + length],
            );
            if let Err(error) = result {
                return Err(error);
            }
            offset += length;
        }
        Ok(total)
    }
"""
    after = """        proof_decrypt_remaining(self.records, session, target, total, 0, 0)
    }
"""
    anchor = "fn proof_measure(remaining:"
    if source.count(before) != 1 or source.count(anchor) != 1:
        raise ValueError("Unexpected Mode 13 ciphertext traversal")
    helper = """fn proof_decrypt_remaining(
    remaining: &[u8],
    session: &TlsSession<'_>,
    target: &mut [u8],
    total: usize,
    offset: usize,
    index: usize,
) -> Result<usize, Mode13Error> {
    let (record, rest) = match parse_record(remaining) {
        Ok(parsed) => parsed,
        Err(_) => return Ok(total),
    };
    let length = record.payload.len() - 24;
    let result = decrypt_record(
        &record,
        session,
        session.sequence_number + index as u64,
        &mut target[offset..offset + length],
    );
    match result {
        Err(error) => Err(error),
        Ok(()) => proof_decrypt_remaining(rest, session, target, total, offset + length, index + 1),
    }
}

"""
    return source.replace(before, after).replace(anchor, helper + anchor)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
