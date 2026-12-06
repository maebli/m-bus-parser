import re
import sys
from pathlib import Path


mode, source, *rest = sys.argv[1:]
source = Path(source)
if mode in ("source", "source-raw"):
    core = Path(rest[0])
    expected = """    pub const fn split_first(&self) -> Option<(&T, &[T])> {
        if let [first, tail @ ..] = self { Some((first, tail)) } else { None }
    }"""
    assert expected in (core / "slice/mod.rs").read_text()
    for name, receivers in {
        "data_information.rs": ("self.0", "data"),
        "value_information.rs": ("self.0", "self.current", "bytes") if mode == "source" else ("self.0", "self.current"),
    }.items():
        path = source / name
        text = path.read_text()
        for receiver in receivers:
            before = receiver + ".split_first()"
            assert before in text
            text = text.replace(before, f"crate::proof_split_first({receiver})")
        assert ".split_first()" not in text
        path.write_text(text)
    library = source / "lib.rs"
    library.write_text(library.read_text() + """

fn proof_split_first<T>(data: &[T]) -> Option<(&T, &[T])> {
    match (data.first(), data.get(1..)) {
        (Some(first), Some(tail)) => Some((first, tail)),
        _ => None,
    }
}
""")
elif mode in ("model", "model-root"):
    text = source.read_text()
    function = "m_bus_application_layer.proof_split_first" if mode == "model-root" else "proof_split_first"
    assert re.search(r"(?m)^def " + re.escape(function) + r"\b", text)
    assert not re.search(r"(?m)^axiom core\.slice\.Slice\.split_first\b", text)
    assert "def core.slice.Slice.split_first" not in text
    source.write_text(re.sub(r"\b" + re.escape(function) + r"\b", "core.slice.Slice.split_first", text))
else:
    raise ValueError(mode)
