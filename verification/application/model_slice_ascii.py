import hashlib
import re
import sys
from pathlib import Path


model, rust_core = map(Path, sys.argv[1:])
source = (rust_core / "slice/ascii.rs").read_bytes()
expected = "d9fb69133eb8e6d87e1b34bb8ec317d411e3438fc7a03a8de80c3f171b55bba3"
if hashlib.sha256(source).hexdigest() != expected:
    raise SystemExit("Unexpected scalar or optimized Rust slice ASCII source")

byte_test = "pub const fn is_ascii(&self) -> bool {\n        *self <= 127\n    }"
if byte_test not in (rust_core / "num/mod.rs").read_text():
    raise SystemExit("Unexpected Rust u8 ASCII predicate")

text = model.read_text()
if "public import TrustedRustStdModel\n" not in text:
    raise SystemExit("The Rust slice ASCII model requires TrustedRustStdModel")

pattern = r"(?m)^axiom core\.slice\.ascii\.SliceU8\.is_ascii\s*:\s*Slice Std\.U8 → Result Bool$"
definition = (
    "def core.slice.ascii.SliceU8.is_ascii : Slice Std.U8 → Result Bool :=\n"
    "  TrustedRustStdModel.sliceAsciiScalar"
)
linked, matched = re.subn(pattern, definition, text)
if matched != 1:
    raise SystemExit("Expected one opaque Rust slice ASCII declaration")
model.write_text(linked)
