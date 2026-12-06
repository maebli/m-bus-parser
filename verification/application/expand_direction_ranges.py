import re
import sys
from pathlib import Path


def expand(match):
    start, end = (int(value, 16) for value in match.groups())
    if not 0 <= start <= end <= 255:
        raise ValueError("Invalid byte range")
    return " | ".join(f"0x{value:02x}" for value in range(start, end + 1))


path = Path(sys.argv[1])
source = path.read_text()
body = re.compile(
    r"(fn uplink_ci\(ci: u8\) -> Option<bool> \{\s*match ci \{\s*)"
    r"((?:0x[\da-f]+(?:\.\.=0x[\da-f]+)?\s*(?:\|\s*|=> Some\((?:true|false)\),\s*))+)"
    r"(_ => None,\s*\}\s*\})"
)
matches = list(body.finditer(source))
if len(matches) != 1:
    raise ValueError("Expected one direction match on a byte")
arms = matches[0].group(2)
expanded = re.sub(r"(0x[\da-f]+)\.\.=(0x[\da-f]+)", expand, arms)
start, end = matches[0].span(2)
path.write_text(source[:start] + expanded + source[end:])
