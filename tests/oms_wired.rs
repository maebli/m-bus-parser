#![cfg(feature = "std")]
#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use m_bus_parser::output::{render_oms_capture, OmsFormat};
use m_bus_parser::{decode_bytes, DecodeOptions};

fn long(control: u8, address: u8, body: &[u8]) -> Vec<u8> {
    let len = (2 + body.len()) as u8;
    let mut bytes = vec![0x68, len, len, 0x68, control, address];
    bytes.extend_from_slice(body);
    let sum = bytes[4..].iter().copied().fold(0u8, u8::wrapping_add);
    bytes.extend([sum, 0x16]);
    bytes
}

#[test]
fn secondary_addressing_examples_still_require_the_slaves_own_response_address() {
    let application = [0x72, 0x78, 0x56, 0x34, 0x12, 0xa7, 0x3d, 1, 7, 5, 0, 0, 0];
    for (address, expected) in [
        (0xfd, "failed"),
        (0xfe, "failed"),
        (1, "passed"),
        (0, "passed"),
    ] {
        let frame = decode_bytes(&long(8, address, &application), &Default::default()).unwrap();
        let report = frame.assess_oms_5_0_1();
        assert!(report
            .findings
            .iter()
            .any(|f| f.rule == "Wired response primary address" && f.status.as_str() == expected));
        assert!(report
            .findings
            .iter()
            .any(|f| f.rule == "Wired application address" && f.status.as_str() == "passed"));
    }
}

#[test]
fn wired_capture_checks_require_an_ordered_exchange() {
    let options = DecodeOptions::default();
    let broadcast = decode_bytes(&[0x10, 0x40, 0xff, 0x3f, 0x16], &options).unwrap();
    let ack = decode_bytes(&[0xe5], &options).unwrap();
    let frames = [broadcast, ack];
    assert!(render_oms_capture(&frames, OmsFormat::Json, Some(1), true)
        .unwrap()
        .contains("Wired silent broadcast"));
    assert!(
        !render_oms_capture(&frames, OmsFormat::Json, Some(1), false)
            .unwrap()
            .contains("Wired silent broadcast")
    );
    let request = decode_bytes(&[0x10, 0x5b, 2, 0x5d, 0x16], &options).unwrap();
    let reply = decode_bytes(&long(8, 3, &[0x78, 1, 0x13, 3]), &options).unwrap();
    let json = render_oms_capture(&[request, reply], OmsFormat::Json, Some(1), true).unwrap();
    let report: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert!(report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["rule"] == "Wired response source" && f["status"] == "failed"));
}

#[test]
fn only_the_current_din_address_is_compared_with_the_application_address() {
    let manufacturer: u16 = (17 << 10) | (4 << 5) | 19;
    for (category, vif, status) in [
        (b'7', 0x79, Some("passed")),
        (b'8', 0x79, Some("failed")),
        (b'8', 0x78, None),
    ] {
        let mut data = vec![0x72, 0x44, 0x33, 0x22, 0x11];
        data.extend(manufacturer.to_le_bytes());
        data.extend([1, 3, 1, 0, 0, 0, 0x0d, vif, 14]);
        data.extend(b"4433221110SDQ");
        data.push(category);
        let frame = decode_bytes(&long(8, 1, &data), &Default::default()).unwrap();
        let report = frame.assess_oms_5_0_1();
        assert!(report
            .findings
            .iter()
            .any(|f| f.rule == "FLAG manufacturer allocation" && f.status.as_str() == "passed"));
        let result = report
            .findings
            .iter()
            .find(|f| f.rule == "Current DIN address conversion")
            .map(|f| f.status.as_str());
        assert_eq!(result, status);
    }
}

#[test]
fn wired_counter_increments_for_fresh_unicast_replies() {
    let request = |control: u8| {
        decode_bytes(&[0x10, control, 1, control + 1, 0x16], &Default::default()).unwrap()
    };
    let reply = |access| {
        decode_bytes(
            &long(
                8,
                1,
                &[
                    0x72, 0x78, 0x56, 0x34, 0x12, 0xa7, 0x3d, 1, 7, access, 0, 0, 0,
                ],
            ),
            &Default::default(),
        )
        .unwrap()
    };
    for (control, access, expected) in [
        (0x7b, 0, Some("passed")),
        (0x7b, 2, Some("failed")),
        (0x5b, 255, None),
    ] {
        let frames = [request(0x5b), reply(255), request(control), reply(access)];
        let report: serde_json::Value = serde_json::from_str(
            &render_oms_capture(&frames, OmsFormat::Json, Some(3), true).unwrap(),
        )
        .unwrap();
        let actual = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["rule"] == "Wired response access number")
            .and_then(|f| f["status"].as_str());
        assert_eq!(actual, expected);
    }
}

#[test]
fn wired_consumption_requires_protection_when_the_sender_selects_mode_five() {
    for (mode, expected) in [(5, Some("failed")), (0, None)] {
        let mut payload = hex::decode("72785634129315330701000000").unwrap();
        payload[12] = mode;
        payload.extend([1, 0x13, 42]);
        let output = decode_bytes(&long(8, 1, &payload), &DecodeOptions::default()).unwrap();
        let report = output.assess_oms_5_0_1();
        let encryption = report
            .findings
            .iter()
            .find(|row| row.rule == "Data point encryption");
        assert_eq!(encryption.map(|row| row.status.as_str()), expected);
    }
}

#[test]
fn wired_application_selection_with_security_disabled_needs_profile_evidence() {
    let payload = hex::decode("5378563412931533030100000000").unwrap();
    let frame = decode_bytes(&long(0x53, 1, &payload), &DecodeOptions::default()).unwrap();
    let report = frame.assess_oms_5_0_1();
    assert!(report
        .findings
        .iter()
        .any(|row| row.rule == "Application protocol encryption"
            && row.status.as_str() == "could_not_check"));
}

#[test]
fn bsi_wired_profile_excludes_clock_commands_even_when_the_offset_is_valid() {
    use m_bus_parser::output::{OmsCaptureOptions, OmsNationalProfile};
    let payload = hex::decode("6C78563412931533030100000001000100").unwrap();
    let frame = decode_bytes(&long(0x53, 1, &payload), &DecodeOptions::default()).unwrap();
    let report = frame.assess_oms_with_options(OmsCaptureOptions {
        national_profile: Some(OmsNationalProfile::BsiBidirectional),
        ..Default::default()
    });
    let rule = report
        .findings
        .iter()
        .find(|row| row.rule == "National profile clock service")
        .unwrap();
    assert_eq!(rule.status.as_str(), "failed");
    assert_eq!(rule.reference, "Annex E, Table E.1.4");
}
