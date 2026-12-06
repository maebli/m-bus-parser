import sys
from hashlib import sha256
from pathlib import Path


def project(path):
    source = path.read_text()
    start = source.index("impl<'a> TryFrom<&RawDataRecordHeader<'a>> for ProcessedDataRecordHeader<'a> {")
    end = source.index("\n}\n", start) + 2
    converter = source[start:end]
    if sha256(converter.encode()).hexdigest() != "35ae1b1a3ea7c092ffbc754290e7d7e13aca80ea314ad190068c0cf943a8f6ea":
        raise ValueError("Unexpected processed header converter")
    decode_start = converter.index("        // Decode at one call site")
    coding_start = converter.index("        d.data_field_coding", decode_start)
    decode = """        let mut data_information =
            match DataInformation::try_from(&raw_data_record_header.data_information_block) {
                Ok(information) => information,
                Err(error) => return Err(error.into()),
            };
"""
    tail = converter[coding_start:].replace("d.data_field_coding", "data_information.data_field_coding")
    tail = tail.replace("data_information: data_information.ok()", "data_information: Some(data_information)")
    path.write_text(source[:start] + converter[:decode_start] + decode + tail + source[end:])


if __name__ == "__main__":
    project(Path(sys.argv[1]))
