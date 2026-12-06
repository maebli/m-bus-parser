import sys
from hashlib import sha256
from pathlib import Path
from textwrap import dedent

path = Path(sys.argv[1])
text = path.read_text()
start = text.index("fn validate_format_a_header(")
end = text.index("\n}\n", start) + 2
body = text[start:end]
if sha256(body.encode()).hexdigest() != "880182d5c5b724b31055f92b42826ff3b485d5676a13e622328e0703a15c3e06":
    raise ValueError("Unexpected Format A header validator")
loop_start = body.index("            for block")
loop_end = body.index("\n            }", loop_start) + len("\n            }")
body = body[:loop_start] + "            validate_format_a_blocks(data.get(12..)?)?;" + body[loop_end:]
helper = dedent("""
    fn validate_format_a_blocks(data: &[u8]) -> Option<()> {
        if data.is_empty() {
            return Some(());
        }
        let width = if data.len() < 18 { data.len() } else { 18 };
        let block = data.get(..width)?;
        let (payload, crc) = block.split_last_chunk::<2>()?;
        if crc16_en13757(payload) != u16::from_be_bytes(*crc) {
            return None;
        }
        validate_format_a_blocks(data.get(width..)?)
    }""")
path.write_text(text[:start] + body + "\n" + helper + text[end:])
