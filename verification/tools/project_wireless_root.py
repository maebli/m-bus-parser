import sys
from pathlib import Path

from project_root_records import checked_region, project_records


root_path, application_path = map(Path, sys.argv[1:])
project_records(root_path, application_path)
root = root_path.read_text()
wireless = checked_region(root, "impl<'a> TryFrom<&'a [u8]> for MbusData<'a, WirelessFrame<'a>>", '#[cfg(feature = "std")]\nfn clean_and_convert', "2267bf807266f0ef9e60d91e79b81daf6f1cef16a91d81d5498673da88f7832e")
wireless_projection = """impl<'a> TryFrom<&'a [u8]> for MbusData<'a, WirelessFrame<'a>> {
    type Error = MbusError;

    fn try_from(data: &'a [u8]) -> Result<Self, Self::Error> {
        Ok(Self::from_wireless_frame(WirelessFrame::try_from(data)?))
    }
}

impl<'a> MbusData<'a, WirelessFrame<'a>> {
    pub fn from_crc_free(data: &'a [u8]) -> Result<Self, MbusError> {
        Ok(Self::from_wireless_frame(WirelessFrame::from_crc_free(
            data,
        )?))
    }

    pub fn parse_strict_wireless_afl(data: &'a [u8]) -> Result<Self, MbusError> {
        Self::from_wireless_frame_with(WirelessFrame::try_from(data)?, true).require_application()
    }

    pub(crate) fn from_wireless_frame(frame: WirelessFrame<'a>) -> Self {
        Self::from_wireless_frame_with(frame, false)
    }

    fn from_wireless_frame_with(frame: WirelessFrame<'a>, strict_afl: bool) -> Self {
        match wireless_ell_only(frame.control_field, frame.data) {
            Some(format) => Self::from_wireless_ell(frame, format),
            None if strict_afl => Self::from_wireless_application(
                frame,
                user_data::parse_application_layer_strict_afl(frame.data),
            ),
            None => Self::from_wireless_application(
                frame,
                user_data::parse_application_layer(frame.data),
            ),
        }
    }

    fn from_wireless_ell(
        frame: WirelessFrame<'a>,
        format: user_data::extended_link_layer::EllFormat,
    ) -> Self {
        use user_data::extended_link_layer::ExtendedLinkLayer;
        match frame.data.get(1..) {
            Some(header) => match ExtendedLinkLayer::parse(header, format) {
                Ok((ell, _)) => Self::from_wireless_application(
                    frame,
                    Ok(user_data::UserDataBlock::ExtendedLinkLayerOnly(ell)),
                ),
                Err(error) => Self::from_wireless_application(frame, Err(error)),
            },
            None => Self::from_wireless_application(
                frame,
                Err(m_bus_core::ApplicationLayerError::InsufficientData),
            ),
        }
    }

    fn from_wireless_application(
        frame: WirelessFrame<'a>,
        result: Result<user_data::UserDataBlock<'a>, m_bus_core::ApplicationLayerError>,
    ) -> Self {
        match result {
            Ok(block) => {
                let (block, data_records) = records_from_owned_block(block);
                Self {
                    frame,
                    user_data: Some(block),
                    data_records,
                    application_error: None,
                }
            }
            Err(error) => Self {
                frame,
                user_data: None,
                data_records: None,
                application_error: Some(error),
            },
        }
    }
}

fn format_i_control(control: u8) -> bool {
    matches!(
        control,
        0x47 | 0x00 | 0x10 | 0x20 | 0x30 | 0x01 | 0x11 | 0x21 | 0x31
    )
}

fn format_iii_control(control: u8) -> bool {
    format_i_control(control) || matches!(control, 0x5b | 0x7b)
}

fn wireless_ell_only(
    control: u8,
    data: &[u8],
) -> Option<user_data::extended_link_layer::EllFormat> {
    use user_data::extended_link_layer::EllFormat;
    match data.get(0) {
        Some(&0x8c) if data.len() == 3 && format_i_control(control) => Some(EllFormat::FormatI),
        Some(&0x8e) if data.len() == 11 && format_iii_control(control) => {
            Some(EllFormat::FormatIII)
        }
        _ => None,
    }
}

"""
root_path.write_text(root.replace(wireless, wireless_projection))
