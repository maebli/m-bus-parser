import sys
from pathlib import Path
from textwrap import dedent, indent


def outline(path):
    source = path.read_text()
    start = "        let mut remaining = self.data;\n"
    finish = "        if remaining.iter().any(|byte| *byte != 0x2F)"
    if source.count(start) != 1 or source.count(finish) != 1 or "fn write_descriptors" in source:
        raise ValueError("Expected one compact descriptor writer")
    before, body = source.split(start)
    loop, after = body.split(finish)
    if (not loop.startswith("        let mut written: usize = 0;\n        for record in format.records() {")
            or not loop.endswith("        }\n") or "self" in loop):
        raise ValueError("Unexpected compact descriptor loop")
    call = "        let (written, remaining) = write_descriptors(self.data, format, output)?;\n"
    signature = ("\nfn write_descriptors<'a>(mut remaining: &'a [u8], format: &FormatFrame<'_>, "
        "output: &mut [u8]) -> Result<(usize, &'a [u8]), ApplicationLayerError> {\n")
    helper = signature + indent(dedent(loop), "    ") + "    Ok((written, remaining))\n}\n"
    path.write_text(before + call + finish + after + helper)


if __name__ == "__main__":
    outline(Path(sys.argv[1]))
