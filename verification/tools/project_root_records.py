import hashlib


def checked_region(source, start, end, digest):
    if source.count(start) != 1 or source.count(end) < 1:
        raise ValueError(f"Missing or ambiguous projection region for {start}")
    first = source.index(start)
    last = source.index(end, first)
    body = source[first:last]
    if hashlib.sha256(body.encode()).hexdigest() != digest:
        raise ValueError(f"Unexpected production source in {start}")
    return body


def project_records(root_path, application_path):
    root = root_path.read_text()
    application = application_path.read_text()
    records = checked_region(root, 'fn records_from_block', "impl<'a, F> MbusData", "1894581e7f2374d1450c994ef6c599e945ecc6c55bbfb0e971134e04c49e77a6")
    for marker, digest in (
        ("pub fn data_records(&self)", "ed7639d6ba39ed5de557e4c054423d73de7b4d7e4285fce825d27fde01218a40"),
        ("pub fn is_encrypted(&self) -> Option<bool>", "ad1026174df8e25b46249fbf72fafd296d76e920205b14d5d88e72816e42e82f"),
    ):
        start = application.index(marker)
        end = application.index("\n    }", start) + len("\n    }")
        if application.count(marker) != 1 or hashlib.sha256(application[start:end].encode()).hexdigest() != digest:
            raise ValueError(f"Unexpected application record selection in {marker}")
    for receiver in ("short_tpl_header", "configuration_field"):
        body = f"pub fn is_encrypted(&self) -> bool {{\n        self.{receiver}.is_encrypted()\n    }}"
        if application.count(body) != 1:
            raise ValueError("Unexpected encryption accessor")
    constructors = checked_region(application, 'pub const fn parse_data_records(', 'bitflags::bitflags! {', "ba4a285490d8f38a9779658ac4716a9cdb6f83cd7eead0a7b85f7642d9ffb255")

    owned_records = """fn records_from_owned_block(
    block: user_data::UserDataBlock<'_>,
) -> (user_data::UserDataBlock<'_>, Option<user_data::DataRecords<'_>>) {
    use user_data::{DataRecords, LongTplHeader, ShortTplHeader, UserDataBlock};
    let records = match block {
        UserDataBlock::VariableDataStructureWithLongTplHeader {
            long_tpl_header: LongTplHeader {
                lsb_order,
                short_tpl_header: ShortTplHeader { configuration_field, .. },
                ..
            },
            variable_data_block,
            ..
        } => if configuration_field.is_encrypted() {
            None
        } else {
            Some(DataRecords::with_wire_order(variable_data_block, lsb_order))
        },
        UserDataBlock::VariableDataStructureWithShortTplHeader {
            ref extended_link_layer,
            short_tpl_header: ShortTplHeader { configuration_field, .. },
            variable_data_block,
            ..
        } => {
            let ell_encrypted = match extended_link_layer {
                Some(ell) => ell.is_encrypted(),
                None => false,
            };
            if ell_encrypted || configuration_field.is_encrypted() {
                None
            } else {
                Some(user_data::parse_data_records(variable_data_block))
            }
        },
        UserDataBlock::VariableDataStructureWithoutTplHeader { variable_data_block, .. } =>
            Some(user_data::parse_data_records(variable_data_block)),
        _ => None,
    };
    (block, records)
}

"""
    order_constructor = """    pub const fn with_wire_order(data: &'a [u8], msb_first: bool) -> Self {
        Self {
            offset: 0,
            data,
            msb_first,
        }
    }

"""
    locator = "    pub const fn consumed_bytes(&self) -> usize {"
    if constructors.count(locator) != 1:
        raise ValueError("Expected one record implementation")
    constructors_with_order = constructors.replace(locator, order_constructor + locator)
    root_path.write_text(root.replace(records, records + owned_records))
    application_path.write_text(application.replace(constructors, constructors_with_order))
