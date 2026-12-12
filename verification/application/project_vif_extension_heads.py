import hashlib
from pathlib import Path
import sys

if sys.argv[1] == "--sensor-table-check":
    source = Path(sys.argv[2]).read_bytes()
    expected = {
        "a1fd5803284678c8ee1cb0fc56b79e4d650603be5438af1df00f8c280f809c8e",
        "27c2ab9824430a6b71250b36cad74084d033835fe68b6fe32f883ed366a5b13d",
        "a92b0583303a699c8969e0994c8fe543ea221e0ec4411ea3198627821f5c5ad7",
        "939366d3ee72bf85291f295d11ff63b5df2dd494b35d13c14fe2c657fec13c74",
    }
    if hashlib.sha256(source).hexdigest() not in expected:
        raise SystemExit("Unexpected production value_information.rs for the sensor-table proof")
    sys.exit()

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("fn proof_nonprimary_vif(")
end = source.index("\nfn orthogonal_vife_info", start)
head = source[start:end]
main_mark = "        ValueInformationCoding::MainVIFExtension => {\n"
alt_mark = "        ValueInformationCoding::AlternateVIFExtension => {\n"
text_mark = "        ValueInformationCoding::PlainText =>"
main_start = head.index(main_mark)
alt_start = head.index(alt_mark)
alt_end = head.index(text_mark)
main = head[main_start + len(main_mark):alt_start].removesuffix("        }\n")
alt = head[alt_start + len(alt_mark):alt_end].removesuffix("        }\n")
dispatch = (
    head[:main_start]
    + "        ValueInformationCoding::MainVIFExtension => return proof_main_head(first_vife, second_vife_data),\n"
    + "        ValueInformationCoding::AlternateVIFExtension => return proof_alternate_head(first_vife),\n"
    + head[alt_end:]
)
def outline(name, params, code):
    lines = code.splitlines(keepends=True)
    assert lines[-1] == "            }\n"
    offset = next(index for index, line in enumerate(lines) if line.strip().startswith("match first_vife_data"))
    lines[offset] = lines[offset].replace("match ", "Ok(match ", 1)
    lines[-1] = "            })\n"
    return (f"fn {name}({params}) -> Result<VifInfo, DataInformationError> {{\n" +
            "".join(line[8:] if line.startswith("        ") else line for line in lines) + "}\n")

source = (
    source[:start]
    + dispatch
    + outline("proof_main_head", "first_vife: Option<u8>, second_vife_data: Option<u8>", main)
    + outline("proof_alternate_head", "first_vife: Option<u8>", alt)
    + source[end:]
)
path.write_text(source)
