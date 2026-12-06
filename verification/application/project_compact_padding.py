import sys
from pathlib import Path


def project(path):
    source = path.read_text()
    check = "remaining.iter().any(|byte| *byte != 0x2F)"
    if source.count(check) != 1 or "fn has_trailing_data(" in source:
        raise ValueError("Unexpected compact padding predicate")
    helper = """
fn has_trailing_data(remaining: &[u8]) -> bool {
    if remaining.is_empty() {
        return false;
    }
    remaining[0] != 0x2F || has_trailing_data(&remaining[1..])
}
"""
    path.write_text(source.replace(check, "has_trailing_data(remaining)") + helper)


if __name__ == "__main__":
    project(Path(sys.argv[1]))
