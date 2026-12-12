import sys
from pathlib import Path

mode, path = sys.argv[1], Path(sys.argv[2])
source = path.read_text()
if mode == "marker":
    anchor = "namespace ProductionMarkerRecord\n"
    import_point = source.index("\n\n")
    source = (
        source[:import_point]
        + "\nimport ProductionUnsignedContextProof"
        + source[import_point:]
    )
    original = """  change (do
    let datum ← coding.parse_with_order (input.drop 1#usize) order
    _) ⦃ _ ⦄
  simp only [dataDecoded, bind_ok, Data.get_size]
"""
    contextual = """  change (do
    let datum ← (raw byte).proof_parse_contextual_field coding (input.drop 1#usize) order
    _) ⦃ _ ⦄
  rw [ProductionUnsignedContext.signed (raw byte) coding (input.drop 1#usize) order rfl]
  simp only [dataDecoded, bind_ok, Data.get_size]
"""
    if source.count(anchor) != 1 or source.count(original) != 1:
        raise ValueError("Unexpected marker record field call")
    source = source.replace(original, contextual, 1)
elif mode == "traversal":
    imported = "import ProductionWiredFieldExtent\n"
    if "import FieldExtentOnWireless\n" in source:
        imported = "import FieldExtentOnWireless\n"
    signature = "(coding header).parse_with_order (data.drop size) order = ok decoded"
    extent = "ProductionIteratorClosure.result_exists (extent (coding header) (data.drop size) order)"
    if any(source.count(fragment) != 1 for fragment in (imported, signature, extent)):
        raise ValueError("Unexpected production record traversal")
    source = source.replace(
        imported, imported + "import ProductionContextualFieldExtent\n", 1
    )
    source = source.replace(
        signature,
        "raw.proof_parse_contextual_field (coding header) (data.drop size) order = ok decoded",
        1,
    )
    source = source.replace(
        extent,
        """ProductionIteratorClosure.result_exists
      (ProductionContextualFieldExtent.exact (coding header) (extent (coding header)) raw (data.drop size) order)""",
        1,
    )
else:
    raise ValueError("Expected marker or traversal")
path.write_text(source)
