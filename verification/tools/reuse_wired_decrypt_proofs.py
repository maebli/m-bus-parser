import re
import sys
from pathlib import Path

source, destination = map(Path, sys.argv[1:3])
scope = sys.argv[3:]
if scope not in ([], ["--wireless"]):
    raise ValueError("Unexpected decryption proof target")
prefix = "Wireless" if scope else "Wired"
root = "ProductionWirelessRoot" if scope else "WiredRootAssembly"

files = {
    "DecimalBcdProof": prefix + "ModeBcd",
    "Mode7LengthProof": prefix + "Mode7LiveWidth",
    **{
        name: prefix + name
        for name in (
            "Mode7Suffix", "Mode7PreflightProof", "Mode7WorkerProof",
            "Mode7CompositionProof", "Mode7CompletionBytesProof", "Mode7PlainProof",
            "Mode7CipherRouteProof", "Mode7EncryptedCompositionProof", "Mode7AflCryptoProof",
            "AesCbcWorkerProof", "Mode7CbcCompositionProof", "Mode10PreflightProof",
            "Mode10WorkerProof", "Mode10OutputProof", "Mode10SetupProof",
        )
    },
}
imports = {
    **files,
    "Mode5Iv": root,
    "Mode7Length": root,
    "Mode7LiveWidth": prefix + "Mode7LiveWidth",
    "ProductionMode7": root,
    "ProductionMode10Worker": root,
    "Mode7Bcd": prefix + "ModeBcd",
    "Mode10Bcd": prefix + "ModeBcd",
}
for original, target in files.items():
    content = (source / f"{original}.lean").read_text()
    content = re.sub(
        r"^import (\w+)$", lambda match: f"import {imports[match[1]]}", content, flags=re.M
    )
    content = content.replace("open Aeneas ", "open m_bus_parser Aeneas ")
    if original == "Mode7LengthProof":
        content = content.replace("mode7.encrypted_length", "mode7.proof_encrypted_length")
    (destination / f"{target}.lean").write_text(content)
    print(target)
