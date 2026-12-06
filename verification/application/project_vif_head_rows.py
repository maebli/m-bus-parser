from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
source = path.read_text()
for table in ("main", "alternate"):
    name = f"proof_{table}_head"
    start = source.index(f"fn {name}(")
    end = source.index("\n}", start) + 2
    item = source[start:end]
    gate = item.index("    let Some(first_vife_data)")
    match = item.index("    Ok(match first_vife_data & 0x7F {\n")
    begin = item.index("\n", match) + 1
    stop = item.rindex("    })\n}")
    prelude = item[item.index("{\n") + 2:gate]
    sig = item[:item.index("{\n") + 2]
    body = item[begin:stop]
    starts = [m.start() for m in re.finditer(r"^ {8}(?:0(?:x|b)[0-9A-F_]+|_).*=>", body, re.M)]
    arms = [body[a:b] for a, b in zip(starts, starts[1:] + [len(body)])]
    default = arms.pop()
    assert default.startswith("        _ =>")
    groups = [[], [], [], []]
    for arm in arms:
        codes = [int(code, 0) for code in re.findall(r"0(?:x|b)[0-9A-F_]+", arm.split("=>", 1)[0])]
        assert codes and all(code // 32 == codes[0] // 32 for code in codes)
        groups[codes[0] // 32].append(arm)
    parameter = ", second_vife_data: Option<u8>" if table == "main" else ""
    dispatch = sig + item[gate:match] + "    let code = first_vife_data & 0x7F;\n"
    helpers = []
    for index, group in enumerate(groups):
        takes_second = any("second_vife_data" in arm for arm in group)
        args = ", second_vife_data" if takes_second else ""
        declaration = parameter if takes_second else ""
        helper = f"{name}_{index}"
        if index < 3:
            dispatch += f"    if code < {32 * (index + 1)} {{\n        return {helper}(first_vife_data{args});\n    }}\n"
        else:
            dispatch += f"    {helper}(first_vife_data{args})\n}}\n"
        helpers.append(
            f"fn {helper}(first_vife_data: u8{declaration}) -> Result<VifInfo, DataInformationError> {{\n"
            + prelude + "    Ok(match first_vife_data & 0x7F {\n"
            + "".join(group) + default + "    })\n}\n"
        )
    source = source[:start] + dispatch + "\n".join(helpers) + source[end:]

path.write_text(source)
