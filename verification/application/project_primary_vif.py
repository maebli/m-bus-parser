from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("fn head_vif_info(")
first_arm = source.index("        ValueInformationCoding::Primary => match vif.data & 0x7F {\n", start)
table_start = source.index("\n", first_arm) + 1
table_end = source.index("        },\n        ValueInformationCoding::MainVIFExtension", table_start)
table = source[table_start:table_end]
positions = [match.start() for match in re.finditer(r"^ {12}(?:0x[0-9A-F]+|_).*=>", table, re.MULTILINE)]
arms = [table[left:right] for left, right in zip(positions, positions[1:] + [len(table)])]
groups = [("integral", 0x1F, 4), ("running_time", 0x27, 2), ("power", 0x37, 2),
          ("flow", 0x57, 4), ("temperature", 0x6B, 5), ("parameters", 0x7F, 8)]
missing = arms[-1]
assert missing.startswith("            _ =>")
assert len(arms) == 1 + sum(count for _, _, count in groups)
branch = "    let code = vif.data & 0x7F;\n"
helpers = []
offset = 0
for name, upper, count in groups:
    selected = arms[offset:offset + count]
    for arm in selected:
        numbers = arm.split("=>", 1)[0]
        codes = [int(value, 16) for value in re.findall(r"0x[0-9A-F]+", numbers)]
        previous = groups[len(helpers) - 1][1] if helpers else -1
        assert codes and previous < min(codes) <= max(codes) <= upper
    picked = "".join(selected)
    offset += count
    if name != "parameters":
        branch += f"    if code <= 0x{upper:02X} {{\n        return proof_primary_{name}(vif);\n    }}\n"
    opening, closing = ("match", "}") if name == "running_time" else ("Ok(match", "})")
    helpers.append(
        f"fn proof_primary_{name}(vif: ValueInformationField) -> Result<VifInfo, DataInformationError> {{\n"
        f"    {opening} vif.data & 0x7F {{\n"
        + picked + missing + f"    {closing}\n}}\n\n"
    )
branch += "    proof_primary_parameters(vif)\n"
dispatch = (
    "fn proof_primary_vif(vif: ValueInformationField) -> Result<VifInfo, DataInformationError> {\n"
    + branch + "}\n\n"
)
head_end = source.index("\nfn ", table_end)
head = source[start:head_end]
match_begin = head.index("    Ok(match ValueInformationCoding::from(&vif) {")
signature = head[:match_begin]
outer = signature + """    match ValueInformationCoding::from(&vif) {
        ValueInformationCoding::Primary => proof_primary_vif(vif),
        _ => proof_nonprimary_vif(vif, first_vife, second_vife_data),
    }
}
"""
nonprimary = head.replace("fn head_vif_info", "fn proof_nonprimary_vif", 1)
nonprimary = nonprimary.replace(source[first_arm:table_end + len("        },\n")],
    "        ValueInformationCoding::Primary => unreachable!(),\n", 1)
source = source[:start] + "".join(helpers) + dispatch + outer + "\n" + nonprimary + source[head_end:]
path.write_text(source)

start = source.index("impl<'a> TryFrom<&ValueInformationBlock<'a>>")
end = source.index("\nimpl PartialEq for ValueInformation", start)
converter = source[start:end]
prefix_start = converter.index("        let bytes =")
prefix_end = converter.index("        // A present", prefix_start)
prefix = converter[prefix_start:prefix_end]
assert prefix == """        let bytes = ext.as_ref().map_or(&[][..], |ext| ext.0);
        let first = bytes.first().copied();
        let second = bytes.get(1).copied();
"""
converter = converter[:prefix_start] + "        let (first, second) = proof_vif_prefix(ext.clone());\n" + converter[prefix_end:]
guard_start = converter.index("        if matches!(")
guard_end = converter.index("            return Err(DataInformationError::DataTooShort);", guard_start)
guard = converter[guard_start:guard_end].removeprefix("        if ").removesuffix("\n        {\n")
guard = guard.replace("ext.is_some()", "has_extensions").replace("first.is_none()", "missing_first")
converter = converter[:guard_start] + "        if proof_missing_first(coding, ext.is_some(), first.is_none()) {\n" + converter[guard_end:]
extension_start = converter.index("        let (scale, offset) =")
extension = converter[extension_start:converter.rindex("    }\n}")]
extension = extension.replace("block.value_information.data", "raw_vif").replace("Ok(Self {", "Ok(ValueInformation {")
converter = converter[:extension_start] + """        proof_extended_metadata(coding, block.value_information.data, first, orthogonal, head)
    }
}
"""
helpers = """fn proof_vif_prefix(ext: Option<ValueInformationFieldExtensions<'_>>) -> (Option<u8>, Option<u8>) {
    match ext {
        None => (None, None),
        Some(ext) => (ext.0.first().copied(), ext.0.get(1).copied()),
    }
}

fn proof_missing_first(coding: ValueInformationCoding, has_extensions: bool, missing_first: bool) -> bool {
    """ + guard + """
}

fn proof_extended_metadata<'a>(
    coding: ValueInformationCoding,
    raw_vif: u8,
    first: Option<u8>,
    orthogonal: OrthogonalVifes<'a>,
    head: VifInfo,
) -> Result<ValueInformation<'a>, DataInformationError> {
""" + "\n".join(line[4:] for line in extension.splitlines()) + "\n}\n"
path.write_text(source[:start] + converter + "\n" + helpers + source[end:])
