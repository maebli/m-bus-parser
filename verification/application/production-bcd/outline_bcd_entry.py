from pathlib import Path
import sys


def outline(path):
    source = path.read_text()
    prefix, rest = source.split("fn bcd_to_value_internal(", 1)
    body, suffix = rest.split("\n}\n", 1)
    call = """let (data_value, negative) = if lsb_order {
        bcd_integer_magnitude(bytes.iter())?
    } else {
        bcd_integer_magnitude(bytes.iter().rev())?
    };"""
    cast = """let signed_value = if data_value == 0 {
        0.0
    } else {
        data_value as f64 * sign as f64
    };"""
    if body.count(call) != 1 or body.count(cast) != 1:
        raise ValueError("Unexpected BCD byte traversal or binary64 conversion")
    if "fn proof_bcd_signed_number" in source:
        raise ValueError("BCD conversion is already outlined")
    body = body.replace(call, "let (data_value, negative) = proof_ordered_bcd_magnitude(bytes, lsb_order)?;")
    body = body.replace(cast, "let signed_value = proof_bcd_signed_number(data_value, sign);")
    helper = (cast.removeprefix("let signed_value = ").removesuffix(";"))
    helper = "\nfn proof_bcd_signed_number(data_value: u64, sign: i32) -> f64 {\n    " + helper + "\n}\n"
    path.write_text(prefix + "fn bcd_to_value_internal(" + body + "\n}\n" + suffix + helper)


if __name__ == "__main__":
    outline(Path(sys.argv[1]))
