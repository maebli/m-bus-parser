import sys
from pathlib import Path


def outline(source):
    classifier = "    fn with_identification(error: FrameError, manufacturer_data: &[u8]) -> Self {"
    chain = """            && let Some(bytes) = manufacturer_data
                .get(2..)
                .and_then(|data| data.first_chunk())"""
    if source.count(classifier) != 1 or source.count(chain) != 1:
        raise ValueError("Unexpected wireless identification diagnostic")
    begin = source.index(classifier)
    end = source.index("\n    }", begin)
    if chain not in source[begin:end]:
        raise ValueError("Expected the borrowed chunk closure in the diagnostic classifier")
    return source.replace(chain, """            && let Some(prefix) = manufacturer_data.get(2..6)
            && let Ok(bytes) = <&[u8; 4]>::try_from(prefix)""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(outline(path.read_text()))
