from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text()
start = source.index("impl TryFrom<&DataInformationBlock")
end = source.index("#[derive(Clone, Copy, Debug, Eq)]", start)
converter = source[start:end]
start_loop = converter.index("        if let Some(difes) = possible_difes {")
end_loop = converter.index("        let function_field", start_loop)
loop = converter[start_loop:end_loop]
head = "            for (device_index, dife) in difes.clone().enumerate() {\n"
assert loop.count(head) == 1
body, suffix = loop.split(head, 1)[1].rsplit("            }\n        }\n", 1)
assert not suffix.strip()
assert "if extension_index > MAXIMUM_DATA_INFORMATION_EXTENSIONS" in body
assert body.rstrip().endswith("extension_index += 1;")
next_body = "\n".join(line[12:] for line in body.splitlines())
a = converter.index("        let dif =")
b = converter.index("        let mut extension_bit")
assert converter[b:start_loop] == """        let mut extension_bit = dif & 0x80 != 0;
        let mut extension_index = 1;
        let mut tariff = 0;
        let mut device = 0;
"""
initial = converter[a:b].replace("        let possible_difes = &data_information_block.data_information_field_extension;\n", "")
initial = initial.replace("let mut storage_number", "let storage_number")
projected = converter[:a] + initial + """        let extension_bit = dif & 0x80 != 0;
        let field = &data_information_block.data_information_field;
        match data_information_block.data_information_field_extension.clone() {
            None => proof_dif_finish(field, storage_number, 0, 0, extension_bit, 1),
            Some(difes) => {
                let (storage_number, tariff, device, extension_bit, extension_index) =
                    proof_dife_accumulate(difes, storage_number, 0, 0, extension_bit, 1, 0, 0)?;
                proof_dif_finish(field, storage_number, tariff, device, extension_bit, extension_index)
            }
        }
    }
}

"""
finish = converter[end_loop:converter.rindex("    }\n}")]
finish = finish.replace("data_information_block\n                    .data_information_field\n                    .special_function()", "field.special_function()")
finish = finish.replace("Ok(Self {", "Ok(DataInformation {")
finish = "\n".join(line[4:] for line in finish.splitlines())
tail = """fn proof_dif_finish(
    field: &DataInformationField,
    storage_number: u64,
    tariff: u64,
    device: u64,
    extension_bit: bool,
    extension_index: usize,
) -> Result<DataInformation, DataInformationError> {
    let dif = field.data;
""" + finish + "\n}\n\n"
helper = """fn proof_dife_accumulate(
    mut difes: DataInformationFieldExtensions<'_>,
    mut storage_number: u64,
    mut tariff: u64,
    mut device: u64,
    mut extension_bit: bool,
    mut extension_index: usize,
    mut tariff_index: usize,
    device_index: usize,
) -> Result<(u64, u64, u64, bool, usize), DataInformationError> {
    let Some(dife) = difes.next() else {
        return Ok((storage_number, tariff, device, extension_bit, extension_index));
    };
""" + next_body + """
    proof_dife_accumulate(difes, storage_number, tariff, device, extension_bit, extension_index, tariff_index, device_index + 1)
}

"""
path.write_text(source[:start] + projected + helper + tail + source[end:])
