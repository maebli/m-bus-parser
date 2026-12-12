from pathlib import Path
import sys


def outline(path):
    source = path.read_text()
    signature = "fn integer_to_value_internal(data: &[u8], byte_size: usize, msb_first: bool) -> Data<'_> {"
    before, rest = source.split(signature, 1)
    body, after = rest.split("\n}\n", 1)
    prefix, branch = body.split("    if byte_size > 8 {", 1)
    select = prefix[prefix.index("    let field ="):].strip()
    field, closure = select.split("    let byte_from_low = |index| {\n", 1)
    if not closure.endswith("    };"):
        raise ValueError("Unexpected integer octet selection")
    select_byte = closure.removesuffix("    };")
    wide, narrow = branch.split("    let mut data_value = 0i64;", 1)
    weight = "value * 256.0 + f64::from(if negative { !byte } else { byte })"
    start = "        let magnitude = (0..byte_size).rev().fold(0.0, |value, index| {\n            let byte = byte_from_low(index);\n            "
    stop = "\n        });"
    signed = """if negative {
                -(magnitude + 1.0)
            } else {
                magnitude
            }"""
    if wide.count(start + weight + stop) != 1 or wide.count(signed) != 1:
        raise ValueError("Unexpected wide integer folding operation")
    wide = wide.replace(start + weight + stop, "        let zero = proof_float_zero();\n        let magnitude = proof_wide_fold(field, msb_first, byte_size, negative, zero);")
    wide = wide.replace(signed, "proof_wide_sign(magnitude, negative)").replace("byte_from_low(byte_size - 1)", "proof_wide_byte(field, msb_first, byte_size - 1)")
    prefix = prefix[:prefix.index("    let field =")] + "    " + field.rstrip() + "\n"
    prefix = prefix.replace("DataType::Number(0.0)", "DataType::Number(proof_float_zero())")
    dispatch = prefix + "    if byte_size > 8 {" + wide + "    proof_narrow_integer(data, byte_size, msb_first)"
    narrow_body = "    " + select + "\n    let mut data_value = 0i64;" + narrow
    extra = """
fn proof_wide_byte(field: &[u8], msb_first: bool, index: usize) -> u8 {
""" + select_byte + """}

fn proof_wide_fold(field: &[u8], msb_first: bool, remaining: usize, negative: bool, value: f64) -> f64 {
    if remaining == 0 { return value; }
    let index = remaining - 1;
    let byte = proof_wide_byte(field, msb_first, index);
    let octet = if negative { !byte } else { byte };
    let next = proof_wide_step(value, octet);
    proof_wide_fold(field, msb_first, index, negative, next)
}

fn proof_float_zero() -> f64 { 0.0 }

fn proof_wide_step(value: f64, byte: u8) -> f64 { value * 256.0 + f64::from(byte) }

fn proof_wide_sign(magnitude: f64, negative: bool) -> f64 {
    """ + signed + """
}
"""
    narrow_sig = signature.replace("integer_to_value_internal", "proof_narrow_integer")
    path.write_text(before + signature + dispatch + "\n}\n\n" + narrow_sig + "\n" + narrow_body + "\n}\n" + after + extra)


def outline_narrow(path):
    source = path.read_text()
    start = source.index("fn proof_narrow_integer(")
    head, body = source[:start], source[start:]
    definition, after = body.split("\n}\n", 1)
    start = definition.index("    let field = &data[..byte_size];")
    split = definition.index("    let padding =")
    packing, tail = definition[start:split], definition[split:]
    if "    let mut data_value = 0i64;" not in packing or "    let mut shift = 0u32;" not in packing:
        raise ValueError("Unexpected integer packing state")
    cast = "DataType::Number(data_value as f64)"
    if tail.count(cast) != 1 or tail.count("(data_value << padding) >> padding") != 1:
        raise ValueError("Unexpected integer sign or binary64 conversion")
    tail = tail.replace(cast, "DataType::Number(proof_narrow_float(data_value))")
    helpers = """
fn proof_narrow_float(value: i64) -> f64 { value as f64 }

fn narrow_packing(data: &[u8], byte_size: usize, msb_first: bool) -> (i64, u32) {
""" + packing + "    (data_value, shift)\n}\n"
    path.write_text(head + definition[:start] + "    let (data_value, shift) = narrow_packing(data, byte_size, msb_first);\n" + tail + "\n}\n" + after + helpers)


if __name__ == "__main__":
    outline(Path(sys.argv[1]))
    outline_narrow(Path(sys.argv[1]))
