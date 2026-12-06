import sys
from pathlib import Path


def outline(source):
    wrapper = "        FormatFrame::parse(payload).map(ApplicationPayload::Format)"
    if source.count(wrapper) != 1:
        raise ValueError("Unexpected production format message wrapper")
    return source.replace(wrapper, """        match FormatFrame::parse(payload) {
            Ok(frame) => Ok(ApplicationPayload::Format(frame)),
            Err(error) => Err(error),
        }""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
