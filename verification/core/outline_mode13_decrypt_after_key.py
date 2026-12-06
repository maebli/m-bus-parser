from hashlib import sha256
from pathlib import Path
import sys


def project(source):
    start = source.index("    pub fn decrypt_into(")
    end = source.index("\n    }\n}", start) + len("\n    }")
    definition = source[start:end]
    digest = sha256(definition.encode()).hexdigest()
    if digest != "2438f7baa9f67b5af4a91f671403cd10b64a73b633616d86f03de40ad92a7d34":
        raise ValueError("Unexpected Mode13Payload::decrypt_into body")
    split = definition.index("        let mut total = 0usize;")
    return (
        source[:start]
        + definition[:split]
        + """        self.proof_decrypt_after_key(session, output)
    }

    fn proof_decrypt_after_key(
        &self,
        session: &TlsSession<'_>,
        output: &mut [u8],
    ) -> Result<usize, Mode13Error> {
"""
        + definition[split:]
        + source[end:]
    )


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
