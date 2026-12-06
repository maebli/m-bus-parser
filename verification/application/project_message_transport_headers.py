import sys
from pathlib import Path


def checked_replace(source, before, after):
    if source.count(before) != 1:
        raise ValueError("Unexpected application transport header source")
    return source.replace(before, after)


def project(source):
    source = checked_replace(source, """        let [access, status, config_low, config_high, ..] = data else {
            return Err(ApplicationLayerError::InsufficientData);
        };
        Ok(Self {
            control_information,
            access_number: *access,
            status: StatusField::from_bits_truncate(*status),
            configuration_field: ConfigurationField::from_bytes(*config_low, *config_high),
        })""", """        if data.len() < 4 {
            return Err(ApplicationLayerError::InsufficientData);
        }
        Ok(Self {
            control_information,
            access_number: data[0],
            status: StatusField::from_bits_truncate(data[1]),
            configuration_field: ConfigurationField::from_bytes(data[2], data[3]),
        })""")
    return checked_replace(source, """        let [id0, id1, id2, id3, manufacturer0, manufacturer1, version, device_type, rest @ ..] =
            data
        else {
            return Err(ApplicationLayerError::InsufficientData);
        };
        let mut identification = [*id0, *id1, *id2, *id3];
        if lsb_order {
            identification.reverse();
        }
        Ok(Self {
            identification_number: IdentificationNumber::from_bcd_hex_digits(identification)?,
            manufacturer: Self::manufacturer_from_wire([*manufacturer0, *manufacturer1], lsb_order),
            version: *version,
            device_type: DeviceType::from(*device_type),
            short_tpl_header: ShortTplHeader::parse(rest, control_information)?,
            lsb_order,
        })""", """        let rest = data.get(8..).ok_or(ApplicationLayerError::InsufficientData)?;
        let identification = if lsb_order {
            [data[3], data[2], data[1], data[0]]
        } else {
            [data[0], data[1], data[2], data[3]]
        };
        Ok(Self {
            identification_number: IdentificationNumber::from_bcd_hex_digits(identification)?,
            manufacturer: Self::manufacturer_from_wire([data[4], data[5]], lsb_order),
            version: data[6],
            device_type: DeviceType::from(data[7]),
            short_tpl_header: ShortTplHeader::parse(rest, control_information)?,
            lsb_order,
        })""")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))
