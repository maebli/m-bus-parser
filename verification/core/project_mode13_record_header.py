import sys
from pathlib import Path


def checked_replace(source, before, after):
    if source.count(before) != 1:
        raise ValueError("Unexpected TLS record parser source")
    return source.replace(before, after)


def project(source):
    before = """    let [kind, major, minor, length_high, length_low, rest @ ..] = data else {
        return Err(Mode13Error::IncompleteRecord);
    };"""
    after = """    if data.len() < 5 {
        return Err(Mode13Error::IncompleteRecord);
    }
    let kind = &data[0];
    let major = &data[1];
    let minor = &data[2];
    let length_high = &data[3];
    let length_low = &data[4];
    let rest = &data[5..];"""
    if source.count(before) != 1:
        raise ValueError("Unexpected TLS record header source")
    source = source.replace(before, after)
    start = "    let content_type = match kind {"
    finish = "    let version = "
    begin = source.index(start)
    end = source.index(finish, begin)
    branch = """    let content_type = match kind {
        0 => TlsContentType::ChannelRequest,
        20 => TlsContentType::ChangeCipherSpec,
        21 => TlsContentType::Alert,
        22 => TlsContentType::Handshake,
        23 => TlsContentType::ApplicationData,
        _ => return Err(Mode13Error::UnsupportedContentType),
    };
"""
    if source[begin:end] != branch:
        raise ValueError("Unexpected TLS record content-type source")
    helper = """fn proof_tls_content_type(kind: u8) -> Result<TlsContentType, Mode13Error> {
""" + branch.replace("match kind", "match &kind") + """    Ok(content_type)
}

"""
    start = "fn parse_record("
    if source.count(start) != 1:
        raise ValueError("Unexpected TLS record parser source")
    source = source[:begin] + "    let content_type = proof_tls_content_type(*kind)?;\n" + source[end:]
    source = source.replace(start, helper + start)
    source = checked_replace(source, "version != [0, 0]", "*major != 0 || *minor != 0")
    source = checked_replace(source, "version != [3, 3]", "*major != 3 || *minor != 3")
    return checked_replace(source, """    let (payload, remaining) = rest
        .split_at_checked(length)
        .ok_or(Mode13Error::IncompleteRecord)?;""", """    let payload = rest.get(..length).ok_or(Mode13Error::IncompleteRecord)?;
    let remaining = rest.get(length..).ok_or(Mode13Error::IncompleteRecord)?;""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
