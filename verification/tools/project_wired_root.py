import hashlib
import sys
from pathlib import Path

from project_root_records import project_records


path, application_path = map(Path, sys.argv[1:])
project_records(path, application_path)
source = path.read_text()
wired_marker = "impl<'a> TryFrom<&'a [u8]> for MbusData<'a, frames::WiredFrame<'a>>"
wireless_marker = "impl<'a> TryFrom<&'a [u8]> for MbusData<'a, WirelessFrame<'a>>"
if source.count(wired_marker) != 1 or source.count(wireless_marker) != 1:
    raise ValueError("Expected exactly one wired and one wireless root implementation")
start = source.index(wired_marker)
end = source.index(wireless_marker, start)
wired = source[start:end]
if hashlib.sha256(wired.encode()).hexdigest() != "4fc856c9df0ab35abcee184a733213b97a70772b83c634691f468c8d36dfe19b":
    raise ValueError("Unexpected wired root constructor, callback, or assembly body")
assembly_start = wired.index("    fn from_wired_frame_with(")
wrappers = wired[:assembly_start]
wrappers = wrappers.replace("            user_data::parse_application_layer,", "            false,")
wrappers = wrappers.replace("            user_data::parse_application_layer_strict_afl,", "            true,")
wrappers = wrappers.replace("pub fn parse_strict_afl(", "pub fn parse_strict_wired_afl(")
assembly = """    fn from_wired_frame_with(
        frame: frames::WiredFrame<'a>,
        strict_afl: bool,
    ) -> Self {
        match frame {
            frames::WiredFrame::LongFrame { data, .. } => Self::from_wired_payload(frame, data, strict_afl),
            frames::WiredFrame::ControlFrame { data, .. } => Self::from_wired_payload(frame, data, strict_afl),
            _ => Self { frame, user_data: None, data_records: None, application_error: None },
        }
    }

    fn from_wired_payload(frame: frames::WiredFrame<'a>, data: &'a [u8], strict_afl: bool) -> Self {
        match if strict_afl {
            user_data::parse_application_layer_strict_afl(data)
        } else {
            user_data::parse_application_layer(data)
        } {
            Ok(block) => {
                let (block, data_records) = records_from_owned_block(block);
                Self { frame, user_data: Some(block), data_records, application_error: None }
            }
            Err(error) => Self { frame, user_data: None, data_records: None, application_error: Some(error) },
        }
    }

}

"""
path.write_text(source[:start] + wrappers + assembly + source[end:])
