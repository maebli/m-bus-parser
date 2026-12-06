from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("fn orthogonal_vife_info(")
end = source.index("\n}", start) + 2
table = source[start:end]
marker = "        match data & 0x7F {\n"
first = table.index(marker) + len(marker)
split = table.index("        }\n    } else {\n", first)
second = table.index(marker, split) + len(marker)
stop = table.rindex("        }\n    }\n}")
combinable = table[first:split]
ordinary = table[second:stop]
indices = [hit.start() for hit in re.finditer(r"^            (?:0x[0-9A-F]+|_).*=>", ordinary, re.M)]
arms = [ordinary[left:right] for left, right in zip(indices, indices[1:] + [len(ordinary)])]
reserved = arms.pop()
assert reserved.startswith("            _ =>")
groups = [[], [], [], []]
for arm in arms:
    tags = [int(raw, 16) for raw in re.findall(r"0x[0-9A-F]+", arm.split("=>", 1)[0])]
    assert tags and all(tag // 32 == tags[0] // 32 for tag in tags)
    groups[tags[0] // 32].append(arm)

def outline(name, arms):
    return f"fn {name}(data: u8) -> VifInfo {{\n    match data & 0x7F {{\n{arms}    }}\n}}\n\n"

helpers = outline("proof_combinable_row", combinable)
for index, group in enumerate(groups):
    helpers += outline(f"proof_orthogonal_row_{index}", "".join(group) + reserved)

dispatch = table[:table.index("    if combinable_ext")] + """    if combinable_ext {
        return proof_combinable_row(data);
    }
    let code = data & 0x7F;
    if code < 32 {
        proof_orthogonal_row_0(data)
    } else if code < 64 {
        proof_orthogonal_row_1(data)
    } else if code < 96 {
        proof_orthogonal_row_2(data)
    } else {
        proof_orthogonal_row_3(data)
    }
}
"""
path.write_text(source[:start] + helpers + dispatch + source[end:])
