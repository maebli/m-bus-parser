from pathlib import Path
import sys

source, destination = map(Path, sys.argv[1:])
text = source.read_text()
signature = "fn integer_to_value_internal(data: &[u8], byte_size: usize, msb_first: bool) -> Data<'_> {"
body = text.split(signature, 1)[1].split("\n}\n", 1)[0]
selection_start = body.index("    let field = &data[..byte_size];")
wide_branch = body.index("    if byte_size > 8 {", selection_start)
packing_start = body.index("    let mut data_value = 0i64;", wide_branch)
sign_step = body.index("    let padding =", packing_start)
destination.write_text(
    "pub fn narrow_packing(data: &[u8], byte_size: usize, msb_first: bool) -> (i64, u32) {\n"
    + body[selection_start:wide_branch]
    + body[packing_start:sign_step]
    + "    (data_value, shift)\n}\n"
)
