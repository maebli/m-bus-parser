import re
import sys
from pathlib import Path

source, destination = map(Path, sys.argv[1:3])
options = sys.argv[3:]
if options not in ([], ["--wireless"]):
    raise ValueError("Unexpected Mode 13 model option")
prefix = "Wireless" if options else "Wired"
root = "ProductionWirelessRoot" if options else "WiredRootAssembly"
sources = (
    "core/ProductionTlsRecordProof",
    "application/ProductionMode13RecordsProof",
    "application/ProductionMode13AccessProof",
    "core/ProductionTlsPreflightProof",
    "core/ProductionTlsRecordCipherProof",
    "core/TlsPrimitiveProof",
    "core/ProductionTlsDecryptCompositionProof",
    "application/ProductionMode13PublicChainProof",
)
imports = {name.split("/")[-1]: prefix + name.split("/")[-1] for name in sources}
imports.update(
    ProductionMode13Access=root,
    ProductionTlsEffect=root,
    ProductionTlsRecord=root,
    Mode13RecordOnAccess=prefix + "ProductionTlsRecordProof",
    PreflightRecords=prefix + "ProductionTlsRecordProof",
)
for relative in sources:
    path = source / f"{relative}.lean"
    content = path.read_text()
    content = re.sub(r"^import (\w+)$", lambda match: f"import {imports.get(match[1], match[1])}", content, flags=re.M)
    content = content.replace("open Aeneas ", "open m_bus_parser Aeneas ")
    content = content.replace("m_bus_application_layer.m_bus_core", "m_bus_parser.m_bus_core")
    target = imports[path.stem]
    (destination / f"{target}.lean").write_text(content)
    print(target)
