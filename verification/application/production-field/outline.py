from pathlib import Path
import re
import sys

def expose_signed_entry(source):
    encoding_entry = "    pub(crate) fn parse_with_encoding<'a>("
    if encoding_entry not in source:
        return source
    signed_wrapper = """    pub(crate) fn parse_with_order<'a>(
        &self,
        input: &'a [u8],
        msb_first: bool,
    ) -> Result<Data<'a>, DataRecordError> {
        self.parse_with_encoding(input, IntegerEncoding::new(msb_first, false))
    }

"""
    constructor = """    pub(crate) const fn new(msb_first: bool, unsigned: bool) -> Self {
        match (msb_first, unsigned) {
            (false, false) => Self::SignedLsb,
            (true, false) => Self::SignedMsb,
            (false, true) => Self::UnsignedLsb,
            (true, true) => Self::UnsignedMsb,
        }
    }
"""
    encoded_start = """    pub(crate) fn parse_with_encoding<'a>(
        &self,
        input: &'a [u8],
        encoding: IntegerEncoding,
    ) -> Result<Data<'a>, DataRecordError> {
        let msb_first = matches!(
            encoding,
            IntegerEncoding::SignedMsb | IntegerEncoding::UnsignedMsb
        );
        let unsigned = matches!(
            encoding,
            IntegerEncoding::UnsignedLsb | IntegerEncoding::UnsignedMsb
        );
        let width = if unsigned {
            self.fixed_integer_width()
        } else {
            None
        };
        if let Some(width) = width {
            let value = read_unsigned_integer(input, width, msb_first)?;
            return Ok(Data {
                value: Some(DataType::Number(value as f64)),
                size: width,
            });
        }
"""
    if any(source.count(fragment) != 1 for fragment in (signed_wrapper, constructor, encoded_start)):
        raise ValueError("Unexpected signed field dispatcher")
    signed_entry = signed_wrapper.split("        self.parse_with_encoding", 1)[0]
    fallback = "        self.parse_with_order(input, msb_first)\n    }\n\n"
    encoded = encoded_start.replace("value as f64", "proof_unsigned_integer_float(value)")
    leaf = "\nfn proof_unsigned_integer_float(value: u64) -> f64 { value as f64 }\n"
    return source.replace(signed_wrapper, "", 1).replace(encoded_start, encoded + fallback + signed_entry, 1) + leaf

def outline(path):
    source = expose_signed_entry(path.read_text())
    prefix, parse = source.split("    pub(crate) fn parse_with_order", 1)
    parse, suffix = parse.split("\n    }\n", 1)
    if parse.count("        macro_rules! integer_to_value {") != 1:
        raise ValueError("Unexpected integer macro")
    before, macro = parse.split("        macro_rules! integer_to_value {", 1)
    macro, dispatch = macro.split("        match self {", 1)
    fixed = re.compile(r"integer_to_value!\(input, (1|2|3|4|6|8)\)")
    dispatch, count = fixed.subn(r"Self::proof_fixed_integer(input, \1, msb_first)", dispatch)
    if count != 6:
        raise ValueError("Unexpected fixed integer cases")
    block = re.compile(r"                        let bytes = input\n.*?^                        }\n", re.M | re.S)
    template = None
    for length in ["length as usize", "4 * length as usize", "48_usize", "64_usize"]:
        matches = [m for m in block.finditer(dispatch) if "match integer_to_value!(bytes, " + length + ")" in m[0]]
        if len(matches) != 1:
            raise ValueError("Unexpected variable integer block")
        body = matches[0][0].replace(length, "width")
        if template is None:
            template = body
        if body != template or body.count("width") != 2:
            raise ValueError("Variable integer blocks differ")
        call = "                        Self::proof_variable_integer(input, " + length + ", msb_first)\n"
        dispatch = dispatch[:matches[0].start()] + call + dispatch[matches[0].end():]
    helpers = ["""    fn proof_fixed_integer(input: &[u8], width: usize, msb_first: bool) -> Result<Data<'_>, DataRecordError> {
        macro_rules! integer_to_value {""" + macro + """        integer_to_value!(input, width)
    }"""]
    tail = template.replace("match integer_to_value!(bytes, width)", "match Self::proof_fixed_integer(bytes, width, msb_first)")
    helpers.append("    fn proof_variable_integer(input: &[u8], width: usize, msb_first: bool) -> Result<Data<'_>, DataRecordError> {\n" + tail + "    }")
    variants = {"DateTypeG":"g", "DateTimeTypeF":"f", "DateTimeTypeJ":"j", "DateTimeTypeI":"i"}
    for case, letter in variants.items():
        arm = re.compile(r"^            Self::" + case + r" => \{\n(.*?)^            }", re.M | re.S)
        matches = list(arm.finditer(dispatch))
        if len(matches) != 1:
            raise ValueError("Unexpected calendar field " + case)
        match = matches[0]
        name = "proof_calendar_" + letter
        body = match[1]
        component = re.compile(r"parse_single_or_every!\(\s*(input\.(?:first\(\)|get\(\d+\))\.ok_or\(DataRecordError::InsufficientData\)\?),\s*(0x[0-9A-F]+),\s*(0x[0-9A-F]+|0),\s*0\s*\)")
        body, count = component.subn(r"Self::proof_time_component(*\1, \2, \3)",body)
        if count != {"g":1,"f":3,"j":3,"i":4}[letter]:
            raise ValueError("Unexpected calendar component count for " + case)
        body = re.sub(r"parse_year!\(input, (\d+), (\d+)\)", r"Self::proof_year(input, \1, \2)",body)
        month = "parse_month!(input.get(4).ok_or(DataRecordError::InsufficientData)?)"
        if letter == "i":
            if body.count(month) != 1:
                raise ValueError("Unexpected Type I month field")
            body = body.replace(month,"Self::proof_type_i_month(*input.get(4).ok_or(DataRecordError::InsufficientData)?)")
        helpers.append(f"    fn {name}(input: &[u8]) -> Result<Data<'_>, DataRecordError> {{\n" + body + "    }")
        dispatch = dispatch[:match.start()] + f"            Self::{case} => Self::{name}(input)," + dispatch[match.end():]
    helpers += [
        "    fn proof_time_component(byte: u8, mask: u8, every: u8) -> SingleEveryOrInvalid<u8> { parse_single_or_every!(byte, mask, every, 0) }",
        "    fn proof_type_i_month(byte: u8) -> SingleEveryOrInvalid<Month> { parse_month!(byte) }",
        "    fn proof_year(input: &[u8], day: usize, month: usize) -> SingleEveryOrInvalid<u16> { parse_year!(input, day, month) }",
    ]
    parse = before + "        match self {" + dispatch + "\n    }\n"
    path.write_text(prefix + "    pub(crate) fn parse_with_order" + parse + "\n" + "\n\n".join(helpers) + "\n" + suffix)

if __name__ == "__main__":
    outline(Path(sys.argv[1]))
