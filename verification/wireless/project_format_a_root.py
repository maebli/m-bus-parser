import sys
from pathlib import Path

path = Path(sys.argv[1])
source = path.read_text()
anchor = "pub(crate) fn normalized_wireless_frame<'a>("
projection = """
pub(crate) fn proof_new_strict_format_a(data: &[u8]) -> Option<wireless_mbus_link_layer::FormatAFrame<'_>> {
    wireless_mbus_link_layer::FormatAFrame::new_strict(data)
}

"""
if source.count(anchor) != 1 or "proof_new_strict_format_a" in source:
    raise ValueError("Unexpected wireless normalization source")
if sys.argv[2:] == ["--without-std"]:
    guarded = '#[cfg(feature = "std")]\n' + anchor
    if source.count(guarded) != 1:
        raise ValueError("Unexpected wireless normalization feature guard")
    source = source.replace(guarded, anchor)
elif sys.argv[2:]:
    raise ValueError("Unexpected wireless normalization option")

path.write_text(source + projection)
