import sys
from pathlib import Path

source = Path(sys.argv[1])
text = source.read_text()
anchor = "impl Iterator for OrthogonalVifes<'_> {"
start = text.index("        loop {\n", text.index(anchor))
end = text.index("\n    }\n}", start)
body = text[start:end]
original = "\n".join(line.strip() for line in body.splitlines()
                     if not line.lstrip().startswith("//"))
assert original == """loop {
let v = self.vife.next()?;
if v.data == 0xFC {
self.combinable_ext = true;
continue;
}
let ext = core::mem::replace(&mut self.combinable_ext, false);
if !ext && v.data & 0x7F == 0x7F {
self.vife = ValueInformationFieldExtensions(&[]);
}
return Some(orthogonal_vife_info(v.data, ext));
}"""
body = """        let (item, next) = proof_orthogonal_next(self.vife.0, self.combinable_ext);
        *self = next;
        item"""
helper = """
fn proof_orthogonal_next(bytes: &[u8], combinable_ext: bool) -> (Option<VifInfo>, OrthogonalVifes<'_>) {
    let Some((byte, tail)) = bytes.split_first() else {
        return (None, OrthogonalVifes { vife: ValueInformationFieldExtensions(bytes), combinable_ext });
    };
    let byte = *byte;
    if byte == 0xFC {
        return proof_orthogonal_next(tail, true);
    }
    let rest = if !combinable_ext && byte & 0x7F == 0x7F { &[] } else { tail };
    (Some(orthogonal_vife_info(byte, combinable_ext)), OrthogonalVifes {
        vife: ValueInformationFieldExtensions(rest),
        combinable_ext: false,
    })
}
"""
text = text[:start] + body + text[end:]
insert = text.index("\n}\n", start) + 3
source.write_text(text[:insert] + helper + text[insert:])
