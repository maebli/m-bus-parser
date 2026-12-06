import re
import sys
from hashlib import sha256
from pathlib import Path

model = Path(sys.argv[1])
rust = Path(sys.argv[2]).read_text()
method = re.search(r"^    pub const fn ok\(self\) -> Option<T>.*?^    }$", rust, re.M | re.S)
if method is None or sha256(method[0].encode()).hexdigest() != "ad85f1b1186178bb3771a0d5f6196be4aee9b3ae37009392f78f94c7d7842428":
    raise ValueError("Unexpected std Result::ok implementation")

source = model.read_text()
external = """axiom core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T)"""
implementation = """def core.result.Result.ok
  {T : Type _} {E : Type _} (value : core.result.Result T E) : Result (Option T) :=
  match value with
  | .Ok item => Aeneas.Std.Result.ok (some item)
  | .Err _ => Aeneas.Std.Result.ok none"""
calls = (
    r"let r3 ←\s*m_bus_core\.Function\.Insts\.CoreConvertTryFromU8FrameError\.try_from"
    r"\s*val1\s*let o[0-9]+ ← core\.result\.Result\.ok r3"
)
if source.count(external) != 1 or source.count("← core.result.Result.ok ") != 2 or len(re.findall(calls, source)) != 2:
    raise ValueError("Unexpected wireless Result::ok model or caller")
model.write_text(source.replace(external, implementation))
