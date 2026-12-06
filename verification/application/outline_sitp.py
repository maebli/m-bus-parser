import hashlib
import sys
from pathlib import Path


def outline(source):
    if hashlib.sha256(source.encode()).hexdigest() != "b1be8567c8d6cda84c32c91c7e769e764249549e33758459ea522ccdab180fb5":
        raise ValueError("Unexpected production SITP iterator")
    start = source.index("    fn next(")
    return source[:start] + """    fn next(&mut self) -> Option<Self::Item> {
        let data = self.0;
        self.0 = &[];
        if proof_sitp_terminal(data) {
            return None;
        }
        if data.len() < 2 {
            return Some(Err(ApplicationLayerError::InsufficientData));
        }
        let size = usize::from(u16::from_le_bytes([data[0], data[1]]));
        let rest = &data[2..];
        if rest.len() < size {
            return Some(Err(ApplicationLayerError::InsufficientData));
        }
        let (fields, next) = rest.split_at(size);
        if fields.len() < 6 {
            return Some(Err(ApplicationLayerError::InvalidPayload {
                field: "SITP block length",
            }));
        }
        self.0 = next;
        Some(Ok(SitpBlock {
            block_id: fields[0],
            block_control: fields[1],
            recipient: fields[2],
            data_selector: fields[3],
            key_id: fields[4],
            key_version: fields[5],
            body: &fields[6..],
        }))
    }
}

fn proof_sitp_terminal(data: &[u8]) -> bool {
    if data.is_empty() {
        return true;
    }
    data.len() == 2 && data[0] == 0 && data[1] == 0
}
"""


def outline_parser(source):
    start = source.index("pub fn parse_sitp(")
    end = source.index("pub(crate) fn require_length", start)
    body = source[start:end]
    if hashlib.sha256(body.encode()).hexdigest() != "4e8e003ce3259cfb7c0f04e362b269864ba129bda85d9520e7d0d5a2a6cd0779":
        raise ValueError("Unexpected production SITP message decoder")
    body = body.replace(
        "    let first = blocks\n        .next()\n        .transpose()?\n        .ok_or(ApplicationLayerError::InsufficientData)?;",
        """    let first = match blocks.next() {
        Some(Ok(block)) => block,
        Some(Err(error)) => return Err(error),
        None => return Err(ApplicationLayerError::InsufficientData),
    };""",
    )
    body = body.replace(
        "        for block in blocks {\n            block?;\n        }",
        "        proof_sitp_remaining(blocks)?;",
    )
    return source[:start] + body + """fn proof_sitp_remaining(blocks: crate::sitp::SitpBlocks<'_>) -> Result<(), ApplicationLayerError> {
    for block in blocks {
        block?;
    }
    Ok(())
}

""" + source[end:]


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
    if len(sys.argv) == 3:
        app = Path(sys.argv[2])
        app.write_text(outline_parser(app.read_text()))
