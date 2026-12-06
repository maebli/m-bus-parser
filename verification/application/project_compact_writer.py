import sys
from hashlib import sha256
from pathlib import Path


def project(path):
    source = path.read_text()
    marker = "\nfn write_descriptors<'a>"
    if source.count(marker) != 1:
        raise ValueError("Expected one outlined compact writer")
    before, original = source.split(marker)
    if sha256(original.encode()).hexdigest() != "62541cf3337177f2a34f0232473c0185fb4a3ef71e67055a6d342d03bc951969":
        raise ValueError("Unexpected compact descriptor writer")
    path.write_text(before + replacement)


replacement = """
fn write_descriptors<'a>(remaining: &'a [u8], format: &FormatFrame<'_>, output: &mut [u8]) -> Result<(usize, &'a [u8]), ApplicationLayerError> {
    write_remaining(remaining, &mut format.records(), output, 0)
}

fn write_remaining<'a>(
    remaining: &'a [u8],
    records: &mut FormatRecords<'_>,
    output: &mut [u8],
    mut written: usize,
) -> Result<(usize, &'a [u8]), ApplicationLayerError> {
    let Some(record) = records.next() else {
        return Ok((written, remaining));
    };
    let Ok(record) = record else {
        return Err(ApplicationLayerError::InvalidPayload { field: "format descriptor" });
    };
    let coding = record
        .header
        .data_information
        .as_ref()
        .map(|information| information.data_field_coding)
        .unwrap_or(DataFieldCoding::SpecialFunctions(
            SpecialFunctions::ManufacturerSpecific,
        ));
    let Some(size) = coding.data_size(remaining) else {
        return Err(ApplicationLayerError::InsufficientData);
    };
    let Some(value) = remaining.get(..size) else {
        return Err(ApplicationLayerError::InsufficientData);
    };
    let Ok(next) = copy_descriptor_bytes(output, written, record.raw_bytes) else {
        return Err(ApplicationLayerError::OutputBufferTooSmall);
    };
    written = next;
    let Ok(next) = copy_descriptor_bytes(output, written, value) else {
        return Err(ApplicationLayerError::OutputBufferTooSmall);
    };
    written = next;
    let Some(remaining) = remaining.get(size..) else {
        return Err(ApplicationLayerError::InsufficientData);
    };
    write_remaining(remaining, records, output, written)
}

fn copy_descriptor_bytes(output: &mut [u8], written: usize, bytes: &[u8]) -> Result<usize, ApplicationLayerError> {
    let Some(end) = written.checked_add(bytes.len()) else {
        return Err(ApplicationLayerError::OutputBufferTooSmall);
    };
    let Some(slot) = output.get_mut(written..end) else {
        return Err(ApplicationLayerError::OutputBufferTooSmall);
    };
    slot.copy_from_slice(bytes);
    Ok(end)
}
"""


if __name__ == "__main__":
    project(Path(sys.argv[1]))
