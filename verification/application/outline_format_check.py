import sys
from pathlib import Path
from textwrap import dedent, indent


def outline(path, recursive=False):
    source = path.read_text()
    loop = '''        for record in frame.records() {
            record.map_err(|_| ApplicationLayerError::InvalidPayload {
                field: "format descriptor",
            })?;
        }
'''
    if source.count(loop + "        Ok(frame)") != 1 or "fn check_descriptors" in source:
        raise ValueError("Expected one final descriptor validation loop")
    outlined = source.replace(loop, "        check_descriptors(&frame)?;\n")
    helper = "\nfn check_descriptors(frame: &FormatFrame<'_>) -> Result<(), ApplicationLayerError> {\n"
    if recursive:
        path.write_text(outlined + helper + """    check_remaining_descriptors(frame.records())
}

fn check_remaining_descriptors(
    mut records: FormatRecords<'_>,
) -> Result<(), ApplicationLayerError> {
    match records.next() {
        None => Ok(()),
        Some(Err(_)) => Err(ApplicationLayerError::InvalidPayload { field: "format descriptor" }),
        Some(Ok(_)) => check_remaining_descriptors(records),
    }
}
""")
        return
    path.write_text(outlined + helper + indent(dedent(loop), "    ") + "    Ok(())\n}\n")


if __name__ == "__main__":
    outline(Path(sys.argv[1]), "--recursive" in sys.argv[2:])
