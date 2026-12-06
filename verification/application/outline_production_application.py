import hashlib
import sys
from pathlib import Path


def select_array(source):
    pattern = """let [_, id0, id1, id2, id3, manufacturer0, manufacturer1, version, device_type] =
            data
        else {"""
    array = """let Ok([_, id0, id1, id2, id3, manufacturer0, manufacturer1, version, device_type]) =
            <&[u8; 9]>::try_from(data)
        else {"""
    if source.count(pattern) != 1:
        raise ValueError("Unexpected secondary address pattern")
    return source.replace(pattern, array)


def outline_identification_order(branch):
    mutable = "let mut identification_number_bytes = ["
    reversal = """        if lsb_order {
            identification_number_bytes.reverse();
        }"""
    if branch.count(mutable) != 1 or branch.count(reversal) != 1:
        raise ValueError("Unexpected long transport identification order")
    helper = """
    fn proof_identification_order(mut bytes: [u8; 4], reverse: bool) -> [u8; 4] {
        if reverse {
            bytes.reverse();
        }
        bytes
    }
"""
    return helper + branch.replace(mutable, "let identification_number_bytes = [").replace(
        reversal, """        let identification_number_bytes =
            Self::proof_identification_order(identification_number_bytes, lsb_order);"""
    )


def outline_fixed_chunks(branch):
    original = """let ([id, [access_number, status, unit1, unit2], first, second], _) =
            body.as_chunks::<4>()"""
    converted = """let Ok([id, [access_number, status, unit1, unit2], first, second]) =
            <&[[u8; 4]; 4]>::try_from(body.as_chunks::<4>().0)"""
    if branch.count(original) != 1:
        raise ValueError("Unexpected fixed data chunks")
    return branch.replace(original, converted)


def outline(source, transport_helpers=False):
    start = "    fn parse(data: &'a [u8], strict_afl: bool) -> Result<Self, ApplicationLayerError> {"
    if source.count(start) != 1 or "fn proof_dispatch_control" in source:
        raise ValueError("Expected one production application dispatcher")
    begin = source.index(start)
    end = source.index("\n}\n", begin)
    dispatcher = source[begin:end]
    if hashlib.sha256(dispatcher.encode()).hexdigest() != "dff1ae62e1d3c11301014f4420be64163be013c7f3297674874d77ac26faee6f":
        raise ValueError("Unexpected production application dispatcher")
    helpers = []

    def extract(marker, name, extra_parameters="", extra_arguments=""):
        nonlocal dispatcher
        arm = dispatcher.index(marker) + len(marker)
        stop = dispatcher.index("\n            }", arm)
        commands = dispatcher[arm:stop]
        dispatcher = dispatcher[:arm] + f"\n                Self::{name}(data{extra_arguments})" + dispatcher[stop:]
        helpers.append(
            f"\n\n    fn {name}(data: &'a [u8]{extra_parameters}) -> Result<Self, ApplicationLayerError> {{"
            + "\n".join(line[8:] if line.startswith("        ") else line for line in commands.split("\n"))
            + "\n    }"
        )

    extract("ControlInformation::SelectSlave => {", "proof_dispatch_select")
    helpers[-1] = select_array(helpers[-1])
    extract("| ControlInformation::DataSentWithLongTransportLayer => {", "proof_dispatch_long",
            ", control_information: ControlInformation, control_information_byte: u8",
            ", control_information, control_information_byte")
    if transport_helpers:
        helpers[-1] = outline_identification_order(helpers[-1])
    extract("ControlInformation::ResponseWithFixedDataStructure => {", "proof_dispatch_fixed",
            ", control_information_byte: u8", ", control_information_byte")
    if transport_helpers:
        helpers[-1] = outline_fixed_chunks(helpers[-1])
    extract("| ControlInformation::DataSentWithShortTransportLayer => {", "proof_dispatch_short",
            ", control_information_byte: u8", ", control_information_byte")
    extract("| ControlInformation::RequestSelectedApplication => {", "proof_dispatch_message",
            ", control_information: ControlInformation", ", control_information")
    extract("ControlInformation::ExtendedLinkLayerI | ControlInformation::ExtendedLinkLayerIII => {",
            "proof_dispatch_nested_ell", ", control_information: ControlInformation, strict_afl: bool",
            ", control_information, strict_afl")

    extract("ControlInformation::ExtendedLinkLayerII => {", "proof_dispatch_ell_ii",
            ", control_information_byte: u8, strict_afl: bool", ", control_information_byte, strict_afl")

    select_start = dispatcher.index("\n        let control_information =")
    select_end = dispatcher.index("\n\n        match control_information", select_start)
    dispatcher = (
        dispatcher[:select_start]
        + "\n        let control_information = Self::proof_dispatch_control(data, control_information_byte)?;"
        + dispatcher[select_end:]
    )
    helpers.append("""

    fn proof_dispatch_control(data: &[u8], byte: u8) -> Result<ControlInformation, ApplicationLayerError> {
        if matches!(byte, 0x92 | 0x93) && data.len() < 5 {
            return Ok(ControlInformation::HashProcedure(byte - 0x90));
        }
        ControlInformation::from(byte)
    }""")
    return source[:begin] + dispatcher + "".join(helpers) + source[end:]


def oms_device_entry():
    return """
pub fn proof_oms_device_type(
    device: m_bus_core::DeviceType,
) -> (m_bus_core::OmsDeviceType, u8) {
    let oms = device.oms_type();
    (oms, u8::from(oms))
}
"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    if sys.argv[2:] not in ([], ["--transport-helpers"]):
        raise ValueError("Unexpected application projection option")
    transport_helpers = bool(sys.argv[2:])
    projected = outline(path.read_text(), transport_helpers=transport_helpers)
    if transport_helpers:
        projected += oms_device_entry()
    path.write_text(projected)
