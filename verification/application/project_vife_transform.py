from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("    let mut combinable_ext = false;", source.index("fn non_metric_units("))
end = source.index("\n}", start)
old = source[start:end]
assert "0x3D => return Some(units)," in old and "0x7F => return None," in old
source = source[:start] + """    if proof_nonmetric_marker(orthogonal.0, false, orthogonal.0.len()) {
        Some(units)
    } else {
        None
    }
}

fn proof_nonmetric_marker(bytes: &[u8], combinable: bool, fuel: usize) -> bool {
    if fuel == 0 {
        return false;
    }
    let Some((byte, tail)) = bytes.split_first() else {
        return false;
    };
    let byte = *byte;
    if byte == 0xFC {
        return proof_nonmetric_marker(tail, true, fuel - 1);
    }
    if !combinable {
        match byte & 0x7F {
            0x3D => return true,
            0x7F => return false,
            _ => {}
        }
    }
    proof_nonmetric_marker(tail, false, fuel - 1)
""" + source[end:]
start = source.index("        let (scale, offset) = orthogonal\n")
end = source.index("        let (head_units, scale)", start)
assert "(s + v.scale, o + v.offset)" in source[start:end]
source = source[:start] + """        let (scale, offset) = proof_vife_fold(
            orthogonal.vife.0,
            orthogonal.combinable_ext,
            (head.scale, head.offset),
            orthogonal.vife.0.len(),
        );
""" + source[end:]
insert = len(source)
source = source[:insert] + """fn proof_vife_fold(
    bytes: &[u8],
    combinable: bool,
    (scale, offset): (isize, isize),
    fuel: usize,
) -> (isize, isize) {
    if fuel == 0 {
        return (scale, offset);
    }
    let Some((byte, tail)) = bytes.split_first() else {
        return (scale, offset);
    };
    let byte = *byte;
    if byte == 0xFC {
        return proof_vife_fold(tail, true, (scale, offset), fuel - 1);
    }
    let info = orthogonal_vife_info(byte, combinable);
    let updated = (scale + info.scale, offset + info.offset);
    if !combinable && byte & 0x7F == 0x7F {
        return updated;
    }
    proof_vife_fold(tail, false, updated, fuel - 1)
}

""" + source[insert:]
source = source.replace("    let units = units?;", "    let Some(units) = units else { return None; };", 1)
function = source.index("fn non_metric_units(")
start = source.index("    let units: Option<(&'static [Unit], isize)> = ", function)
end = source.index("    let Some(units) = units else", start)
table = source[start:end].removeprefix("    let units: Option<(&'static [Unit], isize)> = ").removesuffix(";\n")
assert table.startswith("match coding {") and table.endswith("    }")
source = source[:start] + "    let units = proof_nonmetric_candidates(coding, vif, first_vife);\n" + source[end:]
insert = source.index("\nfn proof_nonmetric_marker", start)
source = source[:insert] + """
fn proof_nonmetric_candidates(
    coding: ValueInformationCoding,
    vif: u8,
    first_vife: Option<u8>,
) -> Option<(&'static [Unit], isize)> {
    """ + table + "\n}\n" + source[insert:]
path.write_text(source)
