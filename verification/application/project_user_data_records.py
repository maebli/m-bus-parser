import sys
from hashlib import sha256
from pathlib import Path


def guarded_method(source, marker, expected):
    if source.count(marker) != 1:
        raise ValueError(f"Expected one UserDataBlock method matching {marker}")
    start = source.index(marker)
    end = source.index("\n    }", start) + len("\n    }")
    if sha256(source[start:end].encode()).hexdigest() != expected:
        raise ValueError(f"Unexpected UserDataBlock method matching {marker}")
    return start, end


def project(path):
    source = path.read_text()
    guarded_method(source, "pub fn is_encrypted(&self) -> Option<bool>", "ad1026174df8e25b46249fbf72fafd296d76e920205b14d5d88e72816e42e82f")
    start, end = guarded_method(source, "pub fn data_records(&self)", "ed7639d6ba39ed5de557e4c054423d73de7b4d7e4285fce825d27fde01218a40")
    path.write_text(source[:start] + replacement + source[end:])


replacement = """pub fn data_records(self) -> Option<DataRecords<'a>> {
        match self {
            Self::VariableDataStructureWithLongTplHeader {
                long_tpl_header,
                variable_data_block,
                ..
            } => {
                if long_tpl_header.is_encrypted() {
                    None
                } else {
                    Some(DataRecords {
                        data: variable_data_block,
                        offset: 0,
                        msb_first: long_tpl_header.lsb_order,
                    })
                }
            }
            Self::VariableDataStructureWithShortTplHeader {
                extended_link_layer,
                short_tpl_header,
                variable_data_block,
                ..
            } => {
                let ell_encrypted = match extended_link_layer {
                    Some(ell) => ell.is_encrypted(),
                    None => false,
                };
                if ell_encrypted || short_tpl_header.is_encrypted() {
                    None
                } else {
                    Some(parse_data_records(variable_data_block))
                }
            }
            Self::VariableDataStructureWithoutTplHeader {
                variable_data_block,
                ..
            } => Some(parse_data_records(variable_data_block)),
            _ => None,
        }
    }"""


if __name__ == "__main__":
    project(Path(sys.argv[1]))
