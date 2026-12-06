import sys
from pathlib import Path
out = Path(sys.argv[1])
options = sys.argv[2:]
if len(options) != len(set(options)) or set(options) - {"--signed", "--plaintext-first"}:
    raise ValueError("Unexpected record proof option")
def rebind(source, name, imports=(), subs=()):
    text=Path(source).read_text()
    for old,new in imports:
        prior=f'import {old}\n'
        assert text.count(prior)==1, (source, prior)
        text=text.replace(prior,''.join(f'import {item}\n' for item in new.split()))
    text=text.replace('open Aeneas ', 'open m_bus_parser Aeneas ')
    text=text.replace('m_bus_application_layer.core.', 'm_bus_parser.core.')
    text=text.replace('m_bus_application_layer.m_bus_core', 'm_bus_parser.m_bus_core')
    for old,new in subs:
        assert text.count(old)==1, (source, old)
        text=text.replace(old,new)
    (out/f'{name}.lean').write_text(text)
rebind('application/ProductionHeaderSizeProof.lean','WirelessMarkerHeaderSizeProof',(('ProductionConsumption','ProductionWirelessRoot'),))
rebind('application/ProductionConsumptionProof.lean','WirelessMarkerConsumptionProof',(('ProductionHeaderSizeProof','WirelessMarkerHeaderSizeProof'),))
rebind('application/ProductionRecordStepsProof.lean','WirelessMarkerStepsProof',(('ProductionConsumptionProof','WirelessMarkerConsumptionProof'),('ProductionRecordCursorProof','WirelessRecordCursorProof')))
rebind('application/DifeScanProof.lean','WirelessMarkerDifeScanProof',(('ProductionDif','ProductionWirelessRoot'),))
rebind('application/ProductionDifMetadataProof.lean','WirelessMarkerDifMetadataProof',(('DifeScanProof','WirelessMarkerDifeScanProof'),))
rebind('application/ProductVifProof.lean','WirelessMarkerVifProof',(('ProductVif','ProductionWirelessRoot'),))
rebind('application/ProductionProcessedHeaderProof.lean','WirelessMarkerProcessedProof',(('DifOnMetadata','WirelessMarkerDifMetadataProof'),('CalendarOnMetadata','WirelessMarkerVifProof')))
rebind('application/RecordAssemblyProof.lean','WirelessMarkerAssemblyProof',(('RecordSize','ProductionWirelessRoot'),))
rebind('application/ProductionMarkerRecordProof.lean','WirelessMarkerRecordProof',(
    ('ProductionRecordVifProof','WirelessMarkerConsumptionProof WirelessMarkerProcessedProof WirelessDifeStdProof WirelessMarkerStepsProof'),
    ('ProductionFieldExtrasProof','WirelessMarkerAssemblyProof')),(
    ('open ProductionVifMetadataPath ProductionRecordIterator ProductionMetadataIterator','open ProductionRecordIterator'),
    ('private theorem header (split : SplitFirstLaw)', 'private theorem header (split : ProductionRecordScan.SplitLaw)'),
    ('theorem marker_exact (split : SplitFirstLaw)', 'theorem marker_exact (split : ProductionRecordScan.SplitLaw)'),
    ('theorem marker_returns (split : SplitFirstLaw)', 'theorem marker_returns (split : ProductionRecordScan.SplitLaw)'),
))
rebind('application/ProductionMarkerIteratorProof.lean','WirelessMarkerIteratorProof',(('WiredMarkerRecordProof','WirelessMarkerRecordProof'),('WiredFullIteratorProof','WirelessMarkerStepsProof')))

if "--signed" in options:
    rebind('application/NarrowPackingProof.lean','PackingOnWirelessInteger',(('NarrowPacking','ProductionWirelessRoot'),),(
        ('WP binary_packing_probe', 'WP m_bus_application_layer m_bus_application_layer.data_information'),))
    rebind('application/production-integer/ProductionWideIntegerProof.lean','WideOnWirelessInteger',(('ProductionInteger.Funs','ProductionWirelessRoot'),))
    rebind('application/production-integer/ProductionNarrowIntegerProof.lean','NarrowOnWirelessInteger',(
        ('PackingOnInteger','PackingOnWirelessInteger'),('ProductionWideIntegerProof','WideOnWirelessInteger')))
    rebind('application/production-integer/ProductionFixedIntegerProof.lean','FixedOnWirelessInteger',(('NarrowOnPublicNumeric','NarrowOnWirelessInteger'),))
    rebind('application/ProductionProcessedRecordProof.lean','ProcessedOnWirelessInteger',(
        ('IteratorOnMetadata','WirelessMarkerStepsProof'),('ProcessedOnRecordMetadata','WirelessMarkerProcessedProof')))
    rebind('application/RecordRelabelProof.lean','RelabelOnWirelessInteger',(('RecordMetadataIterator','ProductionWirelessRoot'),))
    rebind('application/ProductionPrimaryVifProof.lean','PrimaryOnWirelessInteger',(('ProductionPrimaryVif','ProductionWirelessRoot'),))
    plain_first = 'true' if '--plaintext-first' in options else 'false'
    rebind('application/ProductionVifWireProof.lean','VifOnWirelessInteger',
        (('ProductionPrimaryVif','ProductionWirelessRoot'),),
        (('def plaintextFirst : Bool := false', f'def plaintextFirst : Bool := {plain_first}'),))
    rebind('application/ProductionRecordScanProof.lean','WirelessSignedRecordScan',(('ProductionDifeScanProof','WirelessDifeScanProof'),))
    rebind('application/ProductionHeaderStdProof.lean','WirelessSignedStd',(
        ('VifOnNumeric','VifOnWirelessInteger'),('ProductionDifeStdProof','WirelessDifeStdProof'),('ProductionRecordScanProof','WirelessSignedRecordScan')))
    rebind('application/ProductionSignedSampleProof.lean','SignedSampleOnWireless',(
        ('ProductionFixedIntegerProof','FixedOnWirelessInteger'),
        ('ProductionProcessedRecordProof','ProcessedOnWirelessInteger'),
        ('ProductionHeaderStdProof','WirelessSignedStd'),
        ('AssemblyOnRecordMetadata','WirelessMarkerAssemblyProof'),
        ('RecordRelabelProof','RelabelOnWirelessInteger'),
        ('PrimaryOnNumeric','PrimaryOnWirelessInteger'),('VifOnNumeric','VifOnWirelessInteger')))
