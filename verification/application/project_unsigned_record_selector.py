from pathlib import Path
import re
import sys

record_path, vif_path, rust_source = map(Path, sys.argv[1:])
record = record_path.read_text()
vif = vif_path.read_text()

start = """        let mut extensions = extensions.iter();
        match extensions.next().map(|item| item.data) {
            Some(0xFD) => extensions
                .next()
                .is_some_and(|item| matches!(item.data & 0x7F, 0x02 | 0x03)),
"""
iterator = """        self.0
            .iter()
            .copied()
            .map(|data| ValueInformationFieldExtension { data })
"""
if record.count(start) != 1 or vif.count(iterator) != 1:
    raise ValueError("Unexpected Type C selector or VIFE iteration")

direct = """        match extensions.proof_unsigned_selector(0) {
            Some(0xFD) => match extensions.proof_unsigned_selector(1) {
                Some(byte) => matches!(byte & 0x7F, 0x02 | 0x03),
                None => false,
            },
"""
access = """
impl ValueInformationFieldExtensions<'_> {
    pub(crate) fn proof_unsigned_selector(&self, index: usize) -> Option<u8> {
        if self.0.len() <= index {
            None
        } else {
            Some(self.0[index])
        }
    }
}
"""
main = re.compile(r"Some\(selector\) => matches!\(\s*selector & 0x7F,([^)]*)\),")
matches = list(main.finditer(record))
if len(matches) != 1:
    raise ValueError("Unexpected main Type C selectors")
conditions = []
for pattern in matches[0][1].split("|"):
    endpoints = pattern.strip().split("..=")
    if len(endpoints) != 2 or not all(re.fullmatch(r"0x[0-7][0-9A-F]", code) for code in endpoints):
        raise ValueError("Unexpected Type C selector range")
    first, last = endpoints
    if int(first, 16) > int(last, 16):
        raise ValueError("Invalid Type C selector range")
    conditions.append(f"((code >= {first}) & (code <= {last}))")
outcome = "Some(selector) => { let code = selector & 0x7F; " + " | ".join(conditions) + " },"
record = main.sub(lambda _: outcome, record)
context_call = """        let encoding =
            IntegerEncoding::new(msb_first, raw_data_record_header.uses_unsigned_integers());
        let mut data_out = match data_field_coding.parse_with_encoding(rest, encoding) {
"""
if record.count(context_call) != 1:
    raise ValueError("Unexpected contextual record field call")
context_entry = """    fn proof_parse_contextual_field<'a>(
        &self,
        coding: DataFieldCoding,
        payload: &'a [u8],
        msb_first: bool,
    ) -> Result<Data<'a>, DataRecordError> {
        let encoding = IntegerEncoding::new(msb_first, self.uses_unsigned_integers());
        coding.parse_with_encoding(payload, encoding)
    }

"""
context_impl = "impl RawDataRecordHeader<'_> {\n"
if record.count(context_impl) != 1:
    raise ValueError("Unexpected raw record header implementation")
record = record.replace(context_call, """        let mut data_out = match raw_data_record_header
            .proof_parse_contextual_field(data_field_coding, rest, msb_first) {
""", 1)
record = record.replace(context_impl, context_impl + context_entry, 1)
result_to_option = """    pub const fn ok(self) -> Option<T>
    where
        T: [const] Destruct,
        E: [const] Destruct,
    {
        match self {
            Ok(x) => Some(x),
            Err(_) => None,
        }
    }
"""
accessor_tail = "        read_unsigned_integer(payload, width, msb_first).ok()"
if (rust_source / "result.rs").read_text().count(result_to_option) != 1 or record.count(accessor_tail) != 1:
    raise ValueError("Unexpected Result::ok in Type C accessor")
accessor_match = """        match read_unsigned_integer(payload, width, msb_first) {
            Ok(value) => Some(value),
            Err(_) => None,
        }"""
record = record.replace(accessor_tail, accessor_match, 1)
record_path.write_text(record.replace(start, direct, 1))
vif_path.write_text(vif + access)
