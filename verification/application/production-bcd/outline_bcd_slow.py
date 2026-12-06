from pathlib import Path
import sys

def outline(path):
    source = path.read_text()
    begin, rest = source.split("fn bcd_to_value_floating(", 1)
    body, end = rest.split("\n}\n", 1)
    body = "\n".join(line for line in body.splitlines() if not line.lstrip().startswith("//"))
    head, loop = body.split("    let mut data_value = 0.0;\n    let mut current_weight = 1.0;\n    let mut negative = false;\n\n    for i in 0..num_digits {\n", 1)
    loop, final = loop.split("        data_value += f64::from(digit) * current_weight;\n        current_weight *= 10.0;\n    }\n", 1)
    marker = "            negative = true;\n            break;"
    if loop.count(marker) != 1 or "return" in loop.split(marker, 1)[0]:
        raise ValueError("Unexpected BCD sign exit")
    loop = loop.replace(marker, "            return Ok((data_value, true));")
    numeric = """if data_value == 0.0 {
        0.0
    } else {
        data_value * sign as f64
    }"""
    if final.count(numeric) != 1:
        raise ValueError("Unexpected signed floating result")
    final = final.replace(numeric, "proof_bcd_float_sign(data_value, sign)")
    head += """    let (value, weight) = proof_bcd_start();
    let (data_value, negative) = proof_bcd_digits(data, num_digits, lsb_order, 0, value, weight)?;
"""
    loop = "\n".join(line[4:] if line.startswith("    ") else line for line in loop.splitlines())
    helpers = """
fn proof_bcd_digits(
    data: &[u8], num_digits: usize, lsb_order: bool, i: usize, data_value: f64, current_weight: f64,
) -> Result<(f64, bool), DataRecordError> {
    if i == num_digits {
        return Ok((data_value, false));
    }
""" + loop + """
    let (value, weight) = proof_bcd_accumulate(data_value, current_weight, digit);
    proof_bcd_digits(data, num_digits, lsb_order, i + 1, value, weight)
}

fn proof_bcd_start() -> (f64, f64) {
    (0.0, 1.0)
}

fn proof_bcd_accumulate(data_value: f64, current_weight: f64, digit: u8) -> (f64, f64) {
    (data_value + f64::from(digit) * current_weight, current_weight * 10.0)
}

fn proof_bcd_float_sign(data_value: f64, sign: i32) -> f64 {
    """ + numeric + """
}
"""
    path.write_text(begin + "fn bcd_to_value_floating(" + head + final + "\n}\n" + end + helpers)


if __name__ == "__main__":
    outline(Path(sys.argv[1]))
