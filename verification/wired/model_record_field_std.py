import re
import sys
from pathlib import Path

path = Path(sys.argv[1])
model = path.read_text()
namespace = "namespace m_bus_parser\n"
if model.count(namespace) != 1:
    raise SystemExit("Expected one parser namespace")
model = model.replace(namespace, namespace + "\nabbrev F32 := Float32\nabbrev F64 := Float\n")

start = model.index("impl_def core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator ")
end = model.index("\n}", start)
dictionary = model[start:end]
fields = re.findall(r"^  (\w+) :=", dictionary.split(":= {", 1)[1], re.MULTILINE)
if fields in (
    ["next", "size_hint", "fold", "any", "rev"],
    ["next", "size_hint", "nth", "filter", "skip", "fold", "any", "rev"],
):
    model = model[:start] + dictionary.split("\n  size_hint :=", 1)[0] + model[end:]
elif fields != ["next"]:
    raise SystemExit(f"Unexpected reverse iterator fields: {fields}")
path.write_text(model)
