import sys
from pathlib import Path


def link(path, integer_externals):
    model = path.read_text()
    cast = "axiom data_information.proof_record_i8_float : Std.I64 → Result F64"
    opaque = "opaque F64 : Type := Float"
    established = "def proof_narrow_float (value : I64) : Result Float := ok value.val.toInt64.toFloat"
    if model.count(cast) != 1 or model.count(opaque) != 1 or integer_externals.read_text().count(established) != 1:
        raise ValueError("Unexpected one-byte integer conversion boundary")
    implementation = established.replace("proof_narrow_float", "data_information.proof_record_i8_float")
    path.write_text(model.replace(opaque, "abbrev F64 := Float").replace(cast, implementation))


if __name__ == "__main__":
    link(Path(sys.argv[1]), Path(sys.argv[2]))
