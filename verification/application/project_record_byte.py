import sys
from hashlib import sha256
from pathlib import Path


def project(path):
    source = path.read_text()
    integer = source.index("fn integer_to_value_internal(")
    integer_end = source.index("\n}\n", integer) + 2
    parser = source.index("    pub(crate) fn parse_with_order")
    parser_end = source.index("\n    }\n", parser) + len("\n    }")
    if (sha256(source[integer:integer_end].encode()).hexdigest() != "80956f50918044be07a63b5475469dad28bef60aaadbcf8279254aec0f758638"
            or sha256(source[parser:parser_end].encode()).hexdigest() != "a07c04fbe83522b95eb425e23156ac45b011c65f803c50f56ce4d265b7f6cbe4"):
        raise ValueError("Unexpected one-byte integer parser")
    original = source[parser:parser_end].replace("pub(crate) fn parse_with_order", "fn proof_other_record_field", 1)
    path.write_text(source[:parser] + specialized + original + source[parser_end:])


specialized = """    pub(crate) fn parse_with_order<'a>(
        &self,
        input: &'a [u8],
        msb_first: bool,
    ) -> Result<Data<'a>, DataRecordError> {
        match self {
            Self::Integer8Bit => {
                if input.is_empty() {
                    return Err(DataRecordError::InsufficientData);
                }
                Ok(Data {
                    value: Some(DataType::Number(proof_record_i8_float(i64::from(input[0] as i8)))),
                    size: 1,
                })
            }
            _ => self.proof_other_record_field(input, msb_first),
        }
    }

"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    project(path)
    path.write_text(path.read_text() + "\nfn proof_record_i8_float(value: i64) -> f64 { value as f64 }\n")
