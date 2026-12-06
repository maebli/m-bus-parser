import sys
from pathlib import Path

output = Path(sys.argv[1])


def rebind(source, target, imports=(), substitutions=()):
    text = Path(source).read_text()
    for original, replacement in imports:
        before = f"import {original}\n"
        if text.count(before) != 1:
            raise ValueError(f"Expected one {original} import in {source}")
        text = text.replace(before, f"import {replacement}\n")
    text = text.replace("open Aeneas ", "open m_bus_parser Aeneas ")
    text = text.replace("m_bus_application_layer.m_bus_core", "m_bus_parser.m_bus_core")
    text = text.replace("m_bus_application_layer.core", "m_bus_parser.core")
    text = text.replace("_root_.m_bus_application_layer", "_root_.m_bus_parser.m_bus_application_layer")
    text = text.replace("m_bus_application_layer._.StatusField", "m_bus_application_layer.__1.StatusField")
    text = text.replace("m_bus_application_layer._.InternalBitFlags", "m_bus_application_layer.__1.InternalBitFlags")
    for before, after in substitutions:
        if text.count(before) != 1:
            raise ValueError(f"Expected one {before} in {source}")
        text = text.replace(before, after)
    (output / f"{target}.lean").write_text(text)


for name in ("ProductionAflControlsProof", "ProductionAflHeaderProof"):
    rebind(output / f"{name}.lean", name, [("ProductionAuthEntry", "ProductionWirelessRoot")])
rebind("core/ConfigurationModeProof.lean", "WirelessAflModeProof", [("Configuration", "ProductionWirelessRoot")])
rebind("application/ProductionAuthenticationProof.lean", "WirelessAuthenticationProof",
       [("ProductionAuthApplicationDispatchProof", "WirelessProductionApplicationEntryProof")])
rebind("application/ProductionAflFinishProof.lean", "WirelessAflFinishProof",
       [("ProductionAflModeProof", "WirelessAflModeProof"),
        ("ProductionAuthenticationProof", "WirelessAuthenticationProof"),
        ("ProductionAuthPublicDispatchProof", "WirelessRootEllIiPublic")])
rebind("application/ProductionAflNestedProof.lean", "WirelessAflNestedProof",
       [("ProductionAflFinishProof", "WirelessAflFinishProof")])
if "--decrypt" in sys.argv[2:] or "--retain-afl" in sys.argv[2:]:
    rebind("application/ProductionAflShortProof.lean", "WirelessAflShortProof",
           [("ProductionAflNestedProof", "WirelessAflNestedProof"),
            ("AflShortIteratorProof", "WirelessShortIteratorProof")])
    rebind("application/ProductionAflLongProof.lean", "WirelessAflLongProof",
           [("ProductionAflNestedProof", "WirelessAflNestedProof"),
            ("AflLongApplicationProof", "WirelessLongApplicationProof")])
if "--decrypt" in sys.argv[2:]:
    rebind("application/ProductionTplDecryptProof.lean", "WirelessProductionTplDecryptProof",
           [("ProductionTplDecrypt", "ProductionWirelessRoot")])
    rebind("application/ShortTplDispatcherProof.lean", "WirelessShortTplDispatcherProof",
           [("ProductionShortTplDecrypt", "ProductionWirelessRoot")])
    rebind("application/ProductionAflWorkerDispatchProof.lean", "AflWorkerDispatchOnWireless",
           [("WiredRootRecordSelectionConfiguration", "WirelessRootRecordSelectionConfiguration"),
            ("WiredAflModeProof", "WirelessAflModeProof"),
            ("WiredProductionTplDecryptProof", "WirelessProductionTplDecryptProof"),
            ("WiredShortTplDispatcherProof", "WirelessShortTplDispatcherProof"),
            ("WiredMode7CbcCompositionProof", "WirelessMode7CbcCompositionProof"),
            ("WiredMode10SetupProof", "WirelessMode10SetupProof")])
rebind("application/ProductionSelectProof.lean", "WirelessSelectApplicationProof",
       [("ProductionPublicDispatchProof", "WirelessRootEllIiPublic")])
rebind("application/ProductionFixedResponseProof.lean", "WirelessAflFixedResponseProof",
       [("ProductionPublicDispatchProof", "WirelessRootEllIiPublic"),
        ("ProductionLongIdentification", "RootWirelessIdentificationOnWireProof"),
        ("ProductionShortTransportStatus", "WirelessTransportStatusProof")])
rebind("application/ProductionFixedCounterProof.lean", "WirelessAflFixedCounterProof",
       [("ProductionFixedResponseProof", "WirelessAflFixedResponseProof")])
rebind("application/ProductionFixedSemanticProof.lean", "WirelessAflFixedSemanticProof",
       [("ProductionFixedCounterProof", "WirelessAflFixedCounterProof")])
rebind("application/ProductionNestedEllDispatchProof.lean", "NestedEllDispatchOnWireless",
       [("WiredRootEllIi", "WirelessRootEllIi")])
rebind("application/ProductionAflCommandReturnProof.lean", "AflCommandReturnOnWireless",
       [("WiredAflNestedProof", "WirelessAflNestedProof"),
        ("WiredSelectApplicationProof", "WirelessSelectApplicationProof"),
        ("WiredResetSubcode", "WirelessResetSubcode")])
rebind("application/ProductionAflFixedReturnProof.lean", "AflFixedReturnOnWireless",
       [("WiredAflFinishProof", "WirelessAflFinishProof"),
        ("WiredAflFixedSemanticProof", "WirelessAflFixedSemanticProof")])
rebind("application/ProductionEnvelopeReturnProof.lean", "EnvelopeReturnOnWireless",
       [("ProductionNestedEllDispatchProof", "NestedEllDispatchOnWireless"),
        ("WiredAflNestedProof", "WirelessAflNestedProof"),
        ("ProductionCiRecognitionProof", "WirelessCiRecognitionProof"),
        ("WiredTransportStatusProof", "WirelessTransportStatusProof"), ("WiredRootRecordSelection", "WirelessRootRecordSelection")])
rebind("application/ProductionMessageReturnProof.lean", "MessageReturnOnWireless",
       [("ProductionEnvelopeReturnProof", "EnvelopeReturnOnWireless"),
        ("ProductionAflFixedReturnProof", "AflFixedReturnOnWireless"),
        ("ProductionAflCommandReturnProof", "AflCommandReturnOnWireless"),
        ("WiredShortIteratorProof", "WirelessShortIteratorProof"),
        ("WiredLongApplicationProof", "WirelessLongApplicationProof")])

if "--messages" in sys.argv[2:]:
    rebind("application/ProductionMessageProof.lean", "WirelessMessageProof",
           [("ProductionMessagePublic", "ProductionWirelessRoot")])
    rebind("application/ProductionMessagePublicProof.lean", "WirelessMessagePublicProof",
           [("ProductionMessageProof", "WirelessMessageProof"),
            ("ProductionMessageDispatchProof", "WirelessProductionApplicationEntryProof"),
            ("ProductionMessageStdProof", "WirelessRootEllIiPublic")])
    rebind("application/ShortTransportHeaderProof.lean", "WirelessMessageShortTransportHeader",
           [("ShortTransportStatusProof", "WirelessTransportStatusProof")])
    rebind("application/ProductionMessageTransportProof.lean", "WirelessMessageTransportProof",
           [("ProductionMessagePublicProof", "WirelessMessagePublicProof"),
            ("MessageShortTransportHeader", "WirelessMessageShortTransportHeader"),
            ("MessageConfigurationProtection", "WirelessRootRecordSelectionConfiguration"),
            ("MessageIdentificationProof", "RootWirelessIdentificationOnWireProof"),
            ("MessageManufacturerProof", "RootWirelessManufacturerSemantics"),
            ("MessageDeviceProof", "RootProductionWirelessDeviceProof")])
    rebind("application/CompactSignatureProof.lean", "WirelessFormatSignatureProof",
           [("CompactSignature", "ProductionWirelessRoot")])
    rebind("application/ProductionFormatFrameProof.lean", "WirelessFormatFrameProof",
           [("FormatSignatureOnWire", "WirelessFormatSignatureProof")])
    rebind("application/ProductionFormatPaddingProof.lean", "WirelessFormatPaddingProof",
           [("ProductionFormatHeaderInMessageProof", "WirelessFormatFrameProof")])
    rebind("application/ProductionCompactHeaderProof.lean", "WirelessCompactHeaderProof",
           [("ProductionCompactHeaderLowered", "ProductionWirelessRoot")])
    rebind("application/ProductionSitpProof.lean", "WirelessSitpProof",
           [("ProductionMessagePublic", "ProductionWirelessRoot")])
    rebind("wired/ProductionWiredMessageTotalProof.lean", "WirelessMessageTotalProof",
           [("WiredMessageTransportProof", "WirelessMessageTransportProof"),
            ("WiredCompactHeaderProof", "WirelessCompactHeaderProof"),
            ("WiredSitpProof", "WirelessSitpProof")])
    rebind("application/ProductionFormatPayloadReturnProof.lean", "FormatPayloadReturnOnWireless",
           [("WiredFormatPaddingProof", "WirelessFormatPaddingProof")])
    rebind("application/ProductionMessageExactProof.lean", "MessageExactOnWireless",
           [("WiredMessageTransportProof", "WirelessMessageTransportProof"),
            ("WiredAflNestedProof", "WirelessAflNestedProof")],
           [("namespace ProductionWiredMessageExact", "namespace ProductionWirelessMessageExact"),
            ("end ProductionWiredMessageExact", "end ProductionWirelessMessageExact")])
    rebind("application/ProductionClockCoreProof.lean", "WirelessClockProof",
           [("ProductionMessagePublic", "ProductionWirelessRoot")])
    oms_gen5 = "true" if "--oms-gen5" in sys.argv[2:] else "false"
    rebind("wired/ProductionWiredClockProof.lean", "ProductionWirelessClockProof",
           [("WiredClockProof", "WirelessClockProof"),
            ("CalendarProofOnWiredExtent", "CalendarProofOnWirelessExtent")],
           [("def omsGen5 := false", f"def omsGen5 := {oms_gen5}")])

    rebind("application/ProductionMessageClosureProof.lean", "MessageClosureOnWireless",
           [("ProductionMessageReturnProof", "MessageReturnOnWireless"),
            ("ProductionWiredMessageTotalProof", "WirelessMessageTotalProof"),
            ("ProductionWiredClockProof", "ProductionWirelessClockProof"),
            ("ProductionFormatPayloadReturnProof", "FormatPayloadReturnOnWireless")])
