import sys
from pathlib import Path


def bind_slice_first(source):
    imports = "public import Aeneas"
    external = "axiom core.slice.Slice.first {T : Type _} : Slice T → Result (Option T)"
    implementation = (
        "def core.slice.Slice.first {T : Type _} (input : Slice T) : Result (Option T) := "
        "TrustedRustStdModel.sliceFirst input"
    )
    trusted = "public import TrustedRustStdModel"
    if source.count(imports) + source.count(trusted) != 1 or source.count(external) != 1:
        raise ValueError("Unexpected application parser slice model")
    return source.replace(imports, trusted).replace(external, implementation)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(bind_slice_first(path.read_text()))
