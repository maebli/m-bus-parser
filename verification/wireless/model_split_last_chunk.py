import re
import sys
from hashlib import sha256
from pathlib import Path

model = Path(sys.argv[1])
rust = Path(sys.argv[2]).read_text()
method = re.search(r"^    pub const fn split_last_chunk<const N: usize>.*?^    }$", rust, re.M | re.S)
if method is None or sha256(method[0].encode()).hexdigest() != "94c3a51cf3391b87b7a97ee7643448fb9e326bc9e867c7ae0de3ce0c1048df44":
    raise ValueError("Unexpected std split_last_chunk implementation")

source = model.read_text()
external = """axiom core.slice.Slice.split_last_chunk
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (Option ((Slice T) × (Array T N)))"""
implementation = """def core.slice.Slice.split_last_chunk
  {T : Type _} (N : Std.Usize) (data : Slice T) :
  Result (Option ((Slice T) × (Array T N))) :=
  TrustedRustStdModel.sliceSplitLastChunk N data"""
if source.count(external) != 1 or source.count("public import TrustedRustStdModel") != 1:
    raise ValueError("Unexpected extracted split_last_chunk model")
assume = "axiom core.intrinsics.assume : Bool → Result Unit"
if source.count(assume) != 1:
    raise ValueError("Unexpected extracted assume intrinsic")
source = source.replace(external, implementation)
model.write_text(source.replace(
    assume,
    "def core.intrinsics.assume (condition : Bool) : Result Unit := TrustedRustStdModel.assume condition",
))
