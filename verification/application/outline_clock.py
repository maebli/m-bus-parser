import hashlib
import sys
from pathlib import Path


def outline(source):
    loc = "fn parse_clock("
    start = source.index(loc)
    body = source[start:]
    if hashlib.sha256(body.encode()).hexdigest() != "9f62d06f2b7501445523f13ad0dd2ce443e4efe7fdda1b221f060d99b46cf16e":
        raise ValueError("Unexpected production clock decoder")
    check_start = body.index("    let required =")
    check_end = body.index("    let coding =", check_start)
    value_start = body.index("    let value = coding", check_end)
    operation_start = body.index("    let control =")
    operation_end = body.index("    let value_size", operation_start)
    operation = body[operation_start:operation_end]
    check = body[check_start:check_end]
    check = check.replace(
        "        if ![required, 10, required + 4, 14].contains(&payload.len()) {",
        """        let length = payload.len();
        if length != required && length != 10 && length != required + 4 && length != 14 {""",
    )
    check = check.replace(
        "reserved.iter().any(|byte| *byte != 0) || payload.get(10..) != Some(&[0x2F; 4])",
        "proof_bad_clock_reserved(reserved) || proof_bad_clock_padding(payload)",
    )
    prefix = "let payload = payload.strip_prefix(&[0x2F, 0x2F]).unwrap_or(payload);"
    if source.count(prefix) != 1:
        raise ValueError("Unexpected production clock command prefix")
    before = source[:start].replace(prefix, "let payload = proof_strip_clock_prefix(payload);")
    return (
        before
        + body[:operation_start]
        + "    let (operation, value_size, coding) = proof_clock_operation(protocol, payload)?;\n"
        + "    proof_check_clock_layout(payload, value_size, optional_gateway_fields)?;\n"
        + "    let value = proof_decode_clock_value(coding, payload, value_size)?;\n"
        + body[body.index("    Ok((operation, value))", value_start):]
        + """
fn proof_clock_operation(
    protocol: ApplicationProtocol,
    payload: &[u8],
) -> Result<(ClockOperation, usize, DataFieldCoding), ApplicationLayerError> {
"""
        + operation
        + """    if operation == ClockOperation::Set {
        return Ok((operation, 6, DataFieldCoding::DateTimeTypeI));
    }
    Ok((operation, 3, DataFieldCoding::DateTimeTypeJ))
}
"""
        + """
fn proof_check_clock_layout(
    payload: &[u8],
    value_size: usize,
    optional_gateway_fields: bool,
) -> Result<(), ApplicationLayerError> {
"""
        + check
        + "    Ok(())\n}\n"
        + """
fn proof_strip_clock_prefix(payload: &[u8]) -> &[u8] {
    if payload.len() >= 2 && payload[0] == 0x2F && payload[1] == 0x2F {
        &payload[2..]
    } else {
        payload
    }
}

fn proof_bad_clock_reserved(reserved: &[u8]) -> bool {
    match reserved.len() {
        3 => reserved[0] != 0 || reserved[1] != 0 || reserved[2] != 0,
        6 => reserved[0] != 0 || reserved[1] != 0 || reserved[2] != 0
            || reserved[3] != 0 || reserved[4] != 0 || reserved[5] != 0,
        _ => proof_other_reserved_bytes(reserved),
    }
}

fn proof_other_reserved_bytes(reserved: &[u8]) -> bool {
    reserved.iter().any(|byte| *byte != 0)
}

fn proof_bad_clock_padding(payload: &[u8]) -> bool {
    payload[10] != 0x2F || payload[11] != 0x2F || payload[12] != 0x2F || payload[13] != 0x2F
}

fn proof_decode_clock_value(
    coding: DataFieldCoding,
    payload: &[u8],
    width: usize,
) -> Result<DataType<'_>, ApplicationLayerError> {
    let bytes = payload.get(1..1 + width).ok_or(ApplicationLayerError::InsufficientData)?;
    match proof_parse_clock_field(coding, bytes) {
        Ok(data) => data.value.ok_or(ApplicationLayerError::InvalidPayload { field: "clock time" }),
        Err(_) => Err(ApplicationLayerError::InvalidPayload { field: "clock time" }),
    }
}

fn proof_parse_clock_field(
    coding: DataFieldCoding,
    bytes: &[u8],
) -> Result<crate::data_information::Data<'_>, crate::variable_user_data::DataRecordError> {
    coding.parse(bytes, None)
}
"""
    )


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
