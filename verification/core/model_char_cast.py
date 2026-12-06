from pathlib import Path
import sys

path = Path(sys.argv[1])
options = sys.argv[2:]
if options not in ([], ["--parser-root"]):
    raise ValueError("Unexpected character cast model option")
name = "m_bus_core.proof_char_to_u16" if options else "proof_char_to_u16"
source = path.read_text()
opaque = f"axiom {name} : Char → Result Std.U16"
if source.count(opaque) != 1:
    raise ValueError("Unexpected extracted char cast primitive")
path.write_text(source.replace(
    opaque,
    f"def {name} (value : Char) : Result Std.U16 :=\n"
    "  ok (Std.U16.ofNat (value.toNat % 65536) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))))",
))
