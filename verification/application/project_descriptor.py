import sys
from pathlib import Path
from textwrap import dedent, indent


def replace_once(source, original, replacement):
    if source.count(original) != 1:
        raise ValueError(f"Expected one descriptor operation matching {original!r}")
    return source.replace(original, replacement)


def append_descriptor(path, direct_next=False):
    source = path.read_text()
    start = "        let result = (|| {\n"
    finish = "\n        })();"
    if source.count(start) != 1 or source.count(finish) != 1 or "fn read_descriptor" in source:
        raise ValueError("Unexpected FormatRecords closure")
    body = dedent(source.split(start, 1)[1].split(finish, 1)[0])
    body = replace_once(body, "self.remaining = self\n    .remaining", "let rest = remaining")
    body = replace_once(body, "let bytes = self\n    .remaining", "let bytes = remaining")
    body = replace_once(body, "RawDataRecordHeader::try_from(self.remaining)", "RawDataRecordHeader::try_from(remaining)")
    body = replace_once(body, "Ok(FormatRecord {\n    raw_bytes: bytes,\n    header,\n})",
        "Ok((FormatRecord {\n    raw_bytes: bytes,\n    header,\n}, rest))")
    if "self" in body:
        raise ValueError("Unexpected captured descriptor cursor")
    helper = ("\nfn read_descriptor<'a>(remaining: &'a [u8]) -> "
        "Result<(FormatRecord<'a>, &'a [u8]), DataRecordError> {\n" + indent(body, "    ") + "\n}\n")
    if direct_next:
        suffix = """
        if result.is_err() {
            self.remaining = &[];
        }
        Some(result)"""
        closure = start + source.split(start, 1)[1].split(finish, 1)[0] + finish
        replacement = """        match read_descriptor(self.remaining) {
            Ok((record, rest)) => {
                self.remaining = rest;
                Some(Ok(record))
            }
            Err(error) => {
                self.remaining = &[];
                Some(Err(error))
            }
        }"""
        source = replace_once(source, closure + suffix, replacement)
    path.write_text(source + helper)


if __name__ == "__main__":
    append_descriptor(Path(sys.argv[1]), "--direct-next" in sys.argv[2:])
