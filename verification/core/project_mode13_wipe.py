from pathlib import Path
import sys


def project(source):
    call = """        self.proof_decrypt_records(session, target, total)
"""
    failed = """            if let Err(error) = result {
                target.fill(0);
                return Err(error);
            }
"""
    if source.count(call) != 1 or source.count(failed) != 1:
        raise ValueError("Unexpected Mode 13 decryption writeback")
    return source.replace(call, """        match self.proof_decrypt_records(session, target, total) {
            Ok(written) => Ok(written),
            Err(error) => {
                target.fill(0);
                Err(error)
            }
        }
""").replace(failed, """            if let Err(error) = result {
                return Err(error);
            }
""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
