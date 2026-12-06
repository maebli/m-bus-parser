import re
import sys
from pathlib import Path

path = Path(sys.argv[1])
source = path.read_text()
field = """  rfold := fun {B : Type} {F : Type} (opsfunctionFnMutPPairPSharedBPInst :
    core.ops.function.FnMut F (B × T) B) =>
    core.iter.traits.double_ended.DoubleEndedIterator.rfold.default
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
    T) opsfunctionFnMutPPairPSharedBPInst
"""
instance = "  next_back := core.slice.iter.IteratorSliceIter.next_back\n"
if source.count(instance + field) != 1 or source.count("  rfold :=") != 1:
    raise ValueError("Unexpected extra rfold instance field")
projected = source.replace(instance + field, instance, 1)
for line in projected.splitlines():
    if re.search(r"\brfold\b", line) and not any(
        marker in line for marker in ("DoubleEndedIterator.rfold.default", "DoubleEndedIterator::rfold")
    ):
        raise ValueError("Unexpected rfold projection")
path.write_text(projected)
