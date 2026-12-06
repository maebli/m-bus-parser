import sys
from pathlib import Path

directory = Path(sys.argv[1])
options = sys.argv[2:]
if options not in ([], ["--wired"]):
    raise ValueError("Unexpected transport proof option")
wired = bool(options)
prefix = "Wired" if wired else "Wireless"
model = "WiredRootAssembly" if wired else "ProductionWirelessRoot"
status = "«_»" if wired else "__1"


def rebind(source, destination, imports, substitutions=()):
    root = Path(source).read_text()
    for old, new in imports:
        anchor = f"import {old}\n"
        if root.count(anchor) != 1:
            raise ValueError(f"Expected one import {old} in {source}")
        root = root.replace(anchor, f"import {new}\n")
    if root.count("open Aeneas ") != 1:
        raise ValueError(f"Unexpected namespace opening in {source}")
    root = root.replace("open Aeneas ", "open m_bus_parser Aeneas ")
    for old, new in (
        ("m_bus_application_layer.m_bus_core", "m_bus_parser.m_bus_core"),
        ("m_bus_application_layer.core", "m_bus_parser.core"),
        ("m_bus_application_layer._.", f"m_bus_parser.m_bus_application_layer.{status}."),
        *substitutions,
    ):
        root = root.replace(old, new)
    (directory / f"{destination}.lean").write_text(root)


if wired:
    namespaces = (
        ("wireless_mbus_link_layer.m_bus_core", "m_bus_parser.m_bus_core"),
        ("wireless_mbus_link_layer", "m_bus_application_layer"),
    )
    rebind("core/IdentificationProof.lean", "WiredLongIdentificationProof", (
        ("FormatA", model),
    ), namespaces)
    rebind("wireless/ProductionWirelessDeviceProof.lean", "WiredLongDeviceProof", (
        ("ProductionWireless", model),
    ), namespaces)
    rebind("core/ManufacturerSemantics.lean", "WiredLongManufacturerSemantics", (
        ("ManufacturerDirect.Funs", model),
    ))

rebind("application/ShortTransportStatusProof.lean", f"{prefix}TransportStatusProof", (
    ("ApplicationEntry", model),
))
rebind("application/ProductionShortApplicationProof.lean", f"{prefix}ShortApplicationProof", (
    ("ProductionShortTransportStatus", f"{prefix}TransportStatusProof"),
    ("ProductionApplicationEntryProof", f"{prefix}ProductionApplicationEntryProof"),
))
rebind("application/ProductionShortIteratorProof.lean", f"{prefix}ShortIteratorProof", (
    ("ProductionShortApplicationProof", f"{prefix}ShortApplicationProof"),
    ("ProductionPublicDispatchProof", f"{prefix}RootEllIiPublic"),
))
rebind("application/WireManufacturerOrderProof.lean", f"{prefix}LongManufacturerOrderProof", (
    ("ProductManufacturer", model),
))
rebind("core/ManufacturerOnWire.lean", f"{prefix}LongManufacturerWireProof", (
    ("OrderOnManufacturer", f"{prefix}LongManufacturerOrderProof"),
    ("ManufacturerSemantics", "WiredLongManufacturerSemantics" if wired else "RootWirelessManufacturerSemantics"),
))
rebind("application/ProductionLongApplicationProof.lean", f"{prefix}LongApplicationProof", (
    ("ProductionShortIteratorProof", f"{prefix}ShortIteratorProof"),
    ("ProductionLongIdentification", "WiredLongIdentificationProof" if wired else "RootWirelessIdentificationOnWireProof"),
    ("LongManufacturerOnWire", f"{prefix}LongManufacturerWireProof"),
    ("ProductionLongDeviceTotal", "WiredLongDeviceProof" if wired else "RootProductionWirelessDeviceProof"),
), (("ProductionLongDevice.", "ProductionWirelessDevice."),))
