//! Brief summary
//! * is a library for parsing M-Bus frames and user data.
//! * aims to be a modern, open source decoder for wired m-bus protocol decoder for EN 13757-2 physical and link layer, EN 13757-3 application layer of m-bus
//! * was implemented using the publicly available documentation available at <https://m-bus.com/>
//! # Example
//! ```rust
//!
//! use m_bus_core::{FrameError, Function};
//! use wired_mbus_link_layer::{Address, WiredFrame};
//! use m_bus_parser::user_data::parse_application_layer;
//! use m_bus_parser::mbus_data::MbusData;
//!
//! fn try_parse() -> Result<(), m_bus_parser::MbusError> {
//!     let example = vec![
//!         0x68, 0x4D, 0x4D, 0x68, 0x08, 0x01, 0x72, 0x01,
//!         0x00, 0x00, 0x00, 0x96, 0x15, 0x01, 0x00, 0x18,
//!         0x00, 0x00, 0x00, 0x0C, 0x78, 0x56, 0x00, 0x00,
//!         0x00, 0x01, 0xFD, 0x1B, 0x00, 0x02, 0xFC, 0x03,
//!         0x48, 0x52, 0x25, 0x74, 0x44, 0x0D, 0x22, 0xFC,
//!         0x03, 0x48, 0x52, 0x25, 0x74, 0xF1, 0x0C, 0x12,
//!         0xFC, 0x03, 0x48, 0x52, 0x25, 0x74, 0x63, 0x11,
//!         0x02, 0x65, 0xB4, 0x09, 0x22, 0x65, 0x86, 0x09,
//!         0x12, 0x65, 0xB7, 0x09, 0x01, 0x72, 0x00, 0x72,
//!         0x65, 0x00, 0x00, 0xB2, 0x01, 0x65, 0x00, 0x00,
//!         0x1F, 0xB3, 0x16
//!     ];
//!
//!     // Parse the frame
//!     let frame = WiredFrame::try_from(example.as_slice())?;
//!
//!     if let WiredFrame::LongFrame { function, address, data } = frame {
//!         assert_eq!(function, Function::RspUd { acd: false, dfc: false });
//!         assert_eq!(address, Address::Primary(1));
//!         let application_layer = parse_application_layer(data)?;
//!         if let Some(data_records) = application_layer.data_records() {
//!             println!("data_records: {:#?}", data_records.collect::<Result<Vec<_>, _>>()?);
//!         }
//!     }
//!
//!     // Parse everything at once
//!     let parsed_data = MbusData::<WiredFrame>::try_from(example.as_slice())?;
//!     println!("parsed_data: {:#?}", parsed_data);
//!     Ok(())
//! }
//! ```

#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "std")]
#[allow(clippy::indexing_slicing)]
pub mod annotate;
#[cfg(feature = "std")]
mod fixed;
#[cfg(feature = "std")]
pub mod manufacturers;
pub mod mbus_data;
#[cfg(feature = "std")]
pub mod output;
#[cfg(feature = "std")]
mod rscada_xml;
pub use m_bus_application_layer as user_data;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

pub use m_bus_core::decryption;
use m_bus_core::ApplicationLayerError;
// Re-export link layer types for convenience
pub use m_bus_core::{DeviceType, FrameError, Function, OmsDeviceType};
pub use wired_mbus_link_layer::{Address, WiredFrame};
pub use wireless_mbus_link_layer::{
    DetailedFrameError as DetailedWirelessFrameError, FormatABytes, FormatAFrame, ManufacturerId,
    WirelessFrame,
};

#[cfg(feature = "std")]
pub use mbus_data::serialize_mbus_data;
#[cfg(feature = "std")]
pub use output::{
    decode_bytes, decode_capture_bytes, decode_capture_hex, decode_data_records,
    decode_data_records_hex, decode_fragment_frames, decode_fragments, decode_hex,
    decode_hex_bytes, render_bytes, render_hex, DecodeOptions, DecodedOutput, OutputError,
    OutputFormat, RenderOptions,
};

#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[non_exhaustive]
pub enum MbusError {
    FrameError(FrameError),
    WirelessFrameError(wireless_mbus_link_layer::FrameError),
    ApplicationLayerError(ApplicationLayerError),
    DataRecordError(user_data::variable_user_data::DataRecordError),
}

#[cfg(feature = "std")]
impl std::fmt::Display for MbusError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MbusError::FrameError(e) => write!(f, "{e}"),
            MbusError::WirelessFrameError(e) => write!(f, "{:?}", e),
            MbusError::ApplicationLayerError(e) => write!(f, "{e}"),
            MbusError::DataRecordError(e) => write!(f, "{e}"),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for MbusError {}

impl From<FrameError> for MbusError {
    fn from(error: FrameError) -> Self {
        Self::FrameError(error)
    }
}

impl From<ApplicationLayerError> for MbusError {
    fn from(error: ApplicationLayerError) -> Self {
        Self::ApplicationLayerError(error)
    }
}

impl From<user_data::variable_user_data::DataRecordError> for MbusError {
    fn from(error: user_data::variable_user_data::DataRecordError) -> Self {
        Self::DataRecordError(error)
    }
}

impl From<wireless_mbus_link_layer::FrameError> for MbusError {
    fn from(error: wireless_mbus_link_layer::FrameError) -> Self {
        Self::WirelessFrameError(error)
    }
}
