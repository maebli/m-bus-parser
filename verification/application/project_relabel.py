from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("        if let Some(DataType::Text(text)) = data_out.value {")
end = source.index("        let raw_bytes = data", start)
body, separator, tail = source[start:end].partition("        // A data field longer")
assert separator
assert "data_out.value = Some(DataType::InverseCompactProfile" in body
assert "data_out.size" not in body
replacement = "        Self::proof_relabel_data(&mut data_out, processed_data_record_header, msb_first);\n"
changed = source[:start] + replacement + separator + tail + source[end:]
position = changed.index("    // Out of line:", start)
relabel = """    fn proof_relabel_data(
        data_out: &mut Data<'a>,
        processed_data_record_header: &ProcessedDataRecordHeader<'a>,
        msb_first: bool,
    ) {
""" + body + "    }\n\n"
path.write_text(changed[:position] + relabel + changed[position:])
