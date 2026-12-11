use crate::ApplicationLayerError;

#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct AuthenticationHeader<'a> {
    pub message_control: u8,
    pub key_information: Option<u16>,
    pub message_counter: u32,
    pub message_length: Option<u16>,
    pub mac: &'a [u8],
    #[cfg_attr(feature = "serde", serde(skip_serializing))]
    pub transport: &'a [u8],
}

impl<'a> AuthenticationHeader<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self, ApplicationLayerError> {
        if data.len() < 2 || data[0] != 0x90 {
            return Err(ApplicationLayerError::InvalidPayload {
                field: "AFL header",
            });
        }
        let rest = &data[2..];
        let length = data[1] as usize;
        if rest.len() < length {
            return Err(ApplicationLayerError::InsufficientData);
        }
        let (header, transport) = rest.split_at(length);
        Self::parse_header(header, transport)
    }

    pub fn parse_strict(data: &'a [u8]) -> Result<Self, ApplicationLayerError> {
        let header = Self::parse(data)?;
        if header.message_length.is_some() {
            return Err(ApplicationLayerError::InvalidPayload {
                field: "AFL message length",
            });
        }
        Ok(header)
    }

    fn parse_header(header: &'a [u8], transport: &'a [u8]) -> Result<Self, ApplicationLayerError> {
        if header.len() < 3 {
            return Err(ApplicationLayerError::InsufficientData);
        }
        let low = header[0];
        let high = header[1];
        let control = header[2];
        let remaining = &header[3..];
        let controls = AuthenticationControls::parse(low, high, control)?;
        let (key_information, remaining) = if controls.has_key_information {
            if remaining.len() < 2 {
                return Err(ApplicationLayerError::InsufficientData);
            }
            let key_information = u16::from_le_bytes([remaining[0], remaining[1]]);
            (Some(key_information), &remaining[2..])
        } else {
            (None, remaining)
        };
        Self::parse_body(
            control,
            key_information,
            controls.has_message_length,
            remaining,
            transport,
        )
    }

    fn parse_body(
        control: u8,
        key_information: Option<u16>,
        has_message_length: bool,
        remaining: &'a [u8],
        transport: &'a [u8],
    ) -> Result<Self, ApplicationLayerError> {
        if remaining.len() < 4 {
            return Err(ApplicationLayerError::InsufficientData);
        }
        let message_counter =
            u32::from_le_bytes([remaining[0], remaining[1], remaining[2], remaining[3]]);
        let remaining = &remaining[4..];
        let mac_length = AuthenticationControls::mac_length(control)?;
        if remaining.len() < mac_length {
            return Err(ApplicationLayerError::InsufficientData);
        }
        let (mac, remaining) = remaining.split_at(mac_length);
        let message_length =
            Self::parse_message_length(has_message_length, remaining, transport.len())?;
        Self::validate_transport(transport)?;
        Ok(Self {
            message_control: control,
            key_information,
            message_counter,
            message_length,
            mac,
            transport,
        })
    }

    fn parse_message_length(
        has_message_length: bool,
        remaining: &[u8],
        transport_length: usize,
    ) -> Result<Option<u16>, ApplicationLayerError> {
        if has_message_length {
            if remaining.len() != 2 {
                return Err(ApplicationLayerError::InvalidPayload {
                    field: "AFL message length",
                });
            }
            let length = u16::from_le_bytes([remaining[0], remaining[1]]);
            if usize::from(length) != transport_length || length > 16_384 {
                return Err(ApplicationLayerError::InvalidPayload {
                    field: "AFL message length",
                });
            }
            Ok(Some(length))
        } else if !remaining.is_empty() {
            Err(ApplicationLayerError::InvalidPayload {
                field: "AFL length",
            })
        } else {
            Ok(None)
        }
    }

    fn validate_transport(transport: &[u8]) -> Result<(), ApplicationLayerError> {
        if transport.is_empty() || (transport[0] >= 0x8c && transport[0] <= 0x90) {
            return Err(ApplicationLayerError::InvalidPayload {
                field: "AFL transport header",
            });
        }
        Ok(())
    }
}

struct AuthenticationControls {
    has_key_information: bool,
    has_message_length: bool,
}

impl AuthenticationControls {
    fn parse(low: u8, high: u8, control: u8) -> Result<Self, ApplicationLayerError> {
        if low != 0 || high & 0xc1 != 0 {
            return Err(ApplicationLayerError::InvalidPayload {
                field: "fragmented or reserved AFL control",
            });
        }

        let has_key_information = high & 0x02 != 0;
        let has_message_length = high & 0x10 != 0;
        if high & 0x2c != 0x2c
            || control & 0x80 != 0
            || control & 0x20 == 0
            || has_key_information != (control & 0x10 != 0)
            || has_message_length != (control & 0x40 != 0)
        {
            return Err(ApplicationLayerError::InvalidPayload {
                field: "AFL authentication fields",
            });
        }

        Ok(Self {
            has_key_information,
            has_message_length,
        })
    }

    fn mac_length(control: u8) -> Result<usize, ApplicationLayerError> {
        match control & 0x0f {
            5 => Ok(8),
            6 => Ok(12),
            7 => Ok(16),
            _ => Err(ApplicationLayerError::InvalidPayload {
                field: "AFL authentication type",
            }),
        }
    }
}
