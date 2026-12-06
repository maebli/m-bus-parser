import sys
from pathlib import Path


def outline(path):
    source = path.read_text()
    prefix = "    pub const fn from_id(id: u16) -> Result<Self, ApplicationLayerError> {"
    if source.count(prefix) != 1 or "fn proof_char_from_byte" in source:
        raise ValueError("Expected a single manufacturer-word decoder")
    before, function = source.split(prefix)
    body, after = function.split("\n    }", 1)
    lines = body.splitlines()
    for name in ("first_letter", "second_letter", "third_letter"):
        declaration = f"        let {name} = "
        candidates = [i for i, line in enumerate(lines) if line.startswith(declaration) and line.endswith(" as u8 as char;")]
        if len(candidates) != 1:
            raise ValueError(f"Expected one u8-to-char conversion for {name}")
        i = candidates[0]
        byte = lines[i][len(declaration):-len(" as char;")]
        lines[i] = f"{declaration}proof_char_from_byte({byte});"
    helper = "\nconst fn proof_char_from_byte(value: u8) -> char { value as char }\n"
    path.write_text(before + prefix + "\n".join(lines) + "\n    }" + after + helper)


if __name__ == "__main__":
    outline(Path(sys.argv[1]))
