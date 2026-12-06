import sys
from pathlib import Path

model = Path(sys.argv[1])
source = model.read_text()
for name in ("StatusField", "InternalBitFlags"):
    original = f"m_bus_application_layer._.{name}"
    normalized = f"m_bus_application_layer.__1.{name}"
    if original not in source or normalized in source:
        raise ValueError(f"Unexpected emitted names for {name}")
    source = source.replace(original, normalized)
model.write_text(source)
