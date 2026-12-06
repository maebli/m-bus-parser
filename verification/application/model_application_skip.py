import re
import sys
from pathlib import Path


SKIP_NEXT = "core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next"
SLICE_NTH = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.nth"


def replace_one(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Unexpected iterator model for {old}")
    return source.replace(old, new)


def bind_skip(source, status_calls=3):
    source = replace_one(source, "axiom core.intrinsics.cold_path : Result Unit",
                        "def core.intrinsics.cold_path : Result Unit := ok ()")
    source = replace_one(source, "  (self : core.iter.adapters.skip.Skip I) :",
                        "  (nth : I → Std.Usize → Result (Option Clause0_Item × I))\n"
                        "  (self : core.iter.adapters.skip.Skip I) :")
    source = replace_one(source, "traitsiteratorIteratorInst.nth self.iter self.n", "nth self.iter self.n")
    external = (f"axiom {SLICE_NTH}\n"
                "  {T : Type _} :\n  core.slice.iter.Iter T → Std.Usize → Result ((Option T) ×\n"
                "    (core.slice.iter.Iter T))")
    implementation = (f"def {SLICE_NTH} {{T : Type _}} (iter : core.slice.iter.Iter T) (n : Std.Usize) :\n"
                      "    Result (Option T × core.slice.iter.Iter T) := TrustedRustStdModel.sliceNth iter n")
    source = replace_one(source, external, implementation)
    calls = re.escape(SKIP_NEXT) + r"\n\s+\(core.iter.traits.iterator.IteratorSliceIter\s+Std\.U8\)(?=\s)"
    result, count = re.subn(calls, lambda match: match.group() + " " + SLICE_NTH, source)
    if count == 0 or count + 1 != source.count(SKIP_NEXT):
        raise ValueError("Unexpected iterator type at a Skip::next call site")
    ambiguous = "let sf ← _.StatusField.from_bits_truncate "
    if result.count(ambiguous) != status_calls:
        raise ValueError("Unexpected status field call sites")
    return result.replace(ambiguous, "let sf ← _root_.m_bus_application_layer._.StatusField.from_bits_truncate ")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    options = sys.argv[2:]
    if options not in ([], ["--afl"], ["--parser-root"]):
        raise ValueError("Unexpected iterator model option")
    path.write_text(bind_skip(path.read_text(), status_calls=0 if options == ["--parser-root"] else 2 if options else 3))
