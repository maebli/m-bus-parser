from pathlib import Path
import sys


product, rust_core = map(Path, sys.argv[1:])
reverse_iterator = (rust_core / "iter/adapters/rev.rs").read_text()
forwarder = """    fn fold<Acc, F>(self, init: Acc, f: F) -> Acc
    where
        F: FnMut(Acc, Self::Item) -> Acc,
    {
        self.iter.rfold(init, f)
    }"""
if reverse_iterator.count(forwarder) != 1:
    raise ValueError("Unexpected Rust reverse iterator fold")

source = product.read_text()
start = source.index("pub(crate) fn read_unsigned_integer(")
end = source.index("\n}", start)
reader = source[start:end]
call = "bytes.iter().rev().fold(0, append)"
if reader.count(call) != 1:
    raise ValueError("Unexpected unsigned integer byte traversal")
product.write_text(source[:start] + reader.replace(call, "bytes.iter().rfold(0, append)") + source[end:])
