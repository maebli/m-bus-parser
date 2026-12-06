import re
import sys
from pathlib import Path

path = Path(sys.argv[1])
source = path.read_text()
for symbol in ('orthogonal_chain', 'nested_main_vife_info'):
    pattern = rf"(?m)^(def m_bus_application_layer\.value_information\.{symbol}\.closure :=\s*)Unit$"
    source, changed = re.subn(pattern, r"\1_root_.Unit", source)
    if changed != 1:
        raise ValueError(f"Unexpected closure unit for {symbol}")
path.write_text(source)
