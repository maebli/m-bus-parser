import sys
from pathlib import Path


def bind(source, externals):
    lines = source.splitlines()
    models = {
        "core::char::methods::{char}::is_ascii_uppercase":
            "axiom core.char.methods.Char.is_ascii_uppercase : Char → Result Bool",
        "m_bus_core::proof_char_from_byte":
            "axiom m_bus_core.proof_char_from_byte : Std.U8 → Result Char",
    }
    for source_name, declaration in models.items():
        if lines.count(declaration) != 1:
            raise ValueError(f"Expected one external declaration for {source_name}")
        end = lines.index(declaration)
        start = end - 1
        if lines[start] != f'@[rust_fun "{source_name}"]':
            raise ValueError(f"Unexpected extraction attribute for {source_name}")
        while start > 0 and not lines[start].startswith("/-- ["):
            start -= 1
        if not lines[start].startswith(f"/-- [{source_name}]"):
            raise ValueError(f"Unexpected extraction documentation for {source_name}")
        del lines[start:end+1]
    imports = [i for i, line in enumerate(lines)
               if line in ("public import Aeneas", "public import TrustedRustStdModel")]
    if len(imports) != 1:
        raise ValueError("Expected exactly one Aeneas or trusted standard model import")
    position = imports[0]
    lines[position:position+1] = ["public import TrustedRustStdModel", f"public import {externals}"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:3])
    externals = sys.argv[3] if len(sys.argv) == 4 else "WirelessManufacturerExternals"
    target.write_text(bind(source.read_text(), externals))
