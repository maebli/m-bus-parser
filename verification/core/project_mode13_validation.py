import sys
from pathlib import Path


def project(source):
    before = """        let [extension, records @ ..] = data else {
            return Err(Mode13Error::IncompleteRecord);
        };
        if *extension > 1 {
            return Err(Mode13Error::InvalidConfiguration);
        }
        if records.is_empty() {
            return Err(Mode13Error::IncompleteRecord);
        }
        let channel_request = *extension == 0;
        let mut remaining = records;
        while !remaining.is_empty() {
            let (record, rest) = parse_record(remaining)?;
            if channel_request != (record.content_type == TlsContentType::ChannelRequest)
                || (channel_request && !rest.is_empty())
            {
                return Err(Mode13Error::InvalidConfiguration);
            }
            remaining = rest;
        }
"""
    after = """        if data.is_empty() {
            return Err(Mode13Error::IncompleteRecord);
        }
        let extension = data[0];
        let records = &data[1..];
        if extension > 1 {
            return Err(Mode13Error::InvalidConfiguration);
        }
        if records.is_empty() {
            return Err(Mode13Error::IncompleteRecord);
        }
        let channel_request = extension == 0;
        proof_validate_tls_records(records, channel_request)?;
"""
    if source.count(before) != 1:
        raise ValueError("Unexpected Mode 13 validation loop")
    anchor = "impl<'a> Mode13Payload<'a> {"
    if source.count(anchor) != 1:
        raise ValueError("Unexpected Mode 13 payload implementation")
    helper = """fn proof_validate_tls_records(remaining: &[u8], channel_request: bool) -> Result<(), Mode13Error> {
    if remaining.is_empty() {
        return Ok(());
    }
    let (record, rest) = parse_record(remaining)?;
    if channel_request != (record.content_type == TlsContentType::ChannelRequest)
        || (channel_request && !rest.is_empty())
    {
        return Err(Mode13Error::InvalidConfiguration);
    }
    proof_validate_tls_records(rest, channel_request)
}

"""
    return source.replace(before, after).replace(anchor, helper + anchor)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
