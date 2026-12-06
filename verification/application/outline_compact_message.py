import sys
from pathlib import Path


def outline(source):
    wrapper = "        CompactFrame::parse(payload).map(ApplicationPayload::Compact)"
    if source.count(wrapper) != 1:
        raise ValueError("Unexpected production compact message wrapper")
    return source.replace(wrapper, """        match CompactFrame::parse(payload) {
            Ok(frame) => Ok(ApplicationPayload::Compact(frame)),
            Err(error) => Err(error),
        }""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
