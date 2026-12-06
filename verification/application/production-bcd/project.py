from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
start = source.index("fn bcd_integer_magnitude<'a>(")
end = source.index("\nfn bcd_to_value_floating(", start)
decoder = source[start:end]
initial = """    let Some(&first) = bytes.next() else {
        return Ok((0, false));
    };"""
signature = """fn bcd_integer_magnitude<'a>(
    mut bytes: impl Iterator<Item = &'a u8>,
) -> Result<(u64, bool), DataRecordError> {"""
if not decoder.startswith(signature + "\n" + initial + "\n    let high = first"):
    raise ValueError("Unexpected first-byte control flow in BCD magnitude")
first = decoder[decoder.index("    let high = first"):decoder.index("    for &byte")]
first = first.replace("let mut value =", "let value =", 1)
body = decoder.split("    for &byte in bytes {\n", 1)[1]
body, footer = body.split("\n    }\n", 1)
if footer.strip() != "Ok((value, negative))\n}":
    raise ValueError("Unexpected return after BCD iteration")
if not body.endswith("value = value * 100 + u64::from(high * 10 + low);"):
    raise ValueError("Unexpected BCD accumulation step")
body = body.removesuffix("value = value * 100 + u64::from(high * 10 + low);") + "Ok(value * 100 + u64::from(high * 10 + low))"

order = """    if lsb_order {
        bcd_integer_magnitude(bytes.iter())?
    } else {
        bcd_integer_magnitude(bytes.iter().rev())?
    }"""
if source.count("    let (data_value, negative) = " + order.lstrip() + ";") != 1:
    raise ValueError("Unexpected byte order in BCD magnitude")
ordered_call = order.replace("bcd_integer_magnitude", "proof_bcd_magnitude").replace(")?", ")")

with Path(sys.argv[1]).open("a") as out:
    out.write("\nfn proof_first_bcd_byte(first: u8) -> Result<(u64, bool), DataRecordError> {\n")
    out.write(first)
    out.write("    Ok((value, negative))\n}\n")
    out.write("\nfn proof_append_bcd_byte(value: u64, byte: u8) -> Result<u64, DataRecordError> {\n")
    out.write(body)
    out.write("\n}\n")
    out.write("""
fn proof_bcd_tail<'a>(
    bytes: &mut impl Iterator<Item = &'a u8>,
    value: u64,
    negative: bool,
) -> Result<(u64, bool), DataRecordError> {
    match bytes.next() {
        None => Ok((value, negative)),
        Some(&byte) => match proof_append_bcd_byte(value, byte) {
            Err(error) => Err(error),
            Ok(total) => proof_bcd_tail(bytes, total, negative),
        },
    }
}

fn proof_bcd_magnitude<'a>(
    mut bytes: impl Iterator<Item = &'a u8>,
) -> Result<(u64, bool), DataRecordError> {
    let Some(&first) = bytes.next() else {
        return Ok((0, false));
    };
    match proof_first_bcd_byte(first) {
        Err(error) => Err(error),
        Ok((value, negative)) => proof_bcd_tail(&mut bytes, value, negative),
    }
}

fn proof_ordered_bcd_magnitude(bytes: &[u8], lsb_order: bool) -> Result<(u64, bool), DataRecordError> {
""")
    out.write(ordered_call + "\n}\n")
