import sys
from pathlib import Path


def link(source, parser_root=False, wireless_root=False):
    chunks = """axiom core.slice.Slice.as_chunks
  {T : Type _} (N : Std.Usize) :
  Slice T → Result ((Slice (Array T N)) × (Slice T))"""
    implementation = """def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (data : Slice T) :
  Result (Slice (Array T N) × Slice T) := TrustedRustStdModel.sliceChunks N data"""
    status = (
        "let status1 ←\n            m_bus_application_layer._.StatusField.from_bits_truncate status"
        if parser_root
        else "let status1 ← _.StatusField.from_bits_truncate status"
    )
    if wireless_root:
        status = "let status1 ←\n            m_bus_application_layer.__1.StatusField.from_bits_truncate status"
    if source.count(chunks) != 1 or source.count(status) != 1:
        raise ValueError("Unexpected fixed response extraction")
    scope = "_root_.m_bus_parser.m_bus_application_layer" if parser_root else "_root_.m_bus_application_layer"
    status_type = "__1" if wireless_root else "_"
    return source.replace(chunks, implementation).replace(
        status, f"let status1 ← {scope}.{status_type}.StatusField.from_bits_truncate status"
    )


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(link(path.read_text(), "--parser-root" in sys.argv[2:], "--wireless-root" in sys.argv[2:]))
