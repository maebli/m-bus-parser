#![cfg(all(feature = "std", feature = "oms-gen5"))]
#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use m_bus_oms_rules::lpwan::{has_mac_crc, LpwanHeader};
use m_bus_parser::output::{render_oms_capture, OmsFormat};
use m_bus_parser::{decode_hex, DecodeOptions};

const MSNR: &str = "005B44A73D78563412150375900F002C25B30A000021924D4F2FB66E017A75002007109058475F4BC91DF878B80A1B0F98B629024AAC727942BFC549233C0140829B932BE5B9B7";
const MACK: &str = "098378CFC7";
const MERR: &str = "422202A73D7856341215039F07FC0F";
const MCMD: &str = "2D6801370140A853A89304A73D78563412150351E4A0D6";
const MCMD_REQ: &str = "2D68013801D4EF39BC311D7BA73D785634121503089375170000DACEF83C";
const MRSP: &str = "61226A01380122D32DB30481AC1B08A73D78563412150308900F002C25B30A000021924D4F2FB66E017A75002007109058475F4BC91DF878B80A1B0F98B629024AAC727942BFC549233C0140829B936DBE2FD6";

#[test]
fn six_published_annex_q_examples_decode_with_and_without_upper_layers() {
    let options = DecodeOptions::default();
    for (input, access) in [
        (MSNR, Some(0x75)),
        (MACK, None),
        (MERR, None),
        (MCMD, None),
        (MCMD_REQ, Some(8)),
        (MRSP, Some(8)),
    ] {
        let frame = decode_hex(input, &options).unwrap();
        assert_eq!(frame.frame.kind, "lpwan");
        let header = frame.lpwan.as_ref().unwrap();
        assert_eq!(
            header.llc.as_ref().and_then(|llc| llc.access_number),
            access
        );
        let report = frame.assess_oms_5_0_1();
        if input == MCMD_REQ {
            assert_eq!(frame.transport.application_ci, Some(0x93));
            assert_eq!(frame.transport.header_kind.as_deref(), Some("short_tpl"));
            assert!(!report
                .findings
                .iter()
                .any(|f| f.rule == "Transport header for link function"
                    && f.status.as_str() == "failed"));
        }
        for check in report
            .findings
            .iter()
            .filter(|f| f.rule.starts_with("LPWAN"))
        {
            assert_ne!(check.status.as_str(), "failed", "{input}: {}", check.rule);
        }
    }
    let with_key = DecodeOptions {
        key: Some(core::array::from_fn(|i| i as u8)),
        ..Default::default()
    };
    for input in [MSNR, MRSP] {
        let frame = decode_hex(input, &with_key).unwrap();
        assert_eq!(frame.security.decryption_state, "decrypted_authenticated");
        assert_eq!(frame.records.len(), 3);
    }
    let frame = decode_hex(MCMD, &options).unwrap();
    let body = frame.lpwan.unwrap().body.unwrap();
    assert_eq!(body.derivation_counter, Some(1));
    assert_eq!(body.message_counter, Some(311));
    assert_eq!(body.encrypted_blocks, [0x93]);
}

fn packet(body: &[u8]) -> Vec<u8> {
    let mut crc = 0u32;
    for byte in body {
        crc ^= u32::from(*byte) << 24;
        for _ in 0..8 {
            crc = if crc & 0x8000_0000 != 0 {
                (crc << 1) ^ 0xf4ac_fb13
            } else {
                crc << 1
            };
        }
    }
    [body, &crc.to_be_bytes()].concat()
}

#[test]
fn lpwan_checks_table_one_restrictions_and_mac_direction() {
    let status = |mac, ci, rule| {
        let bytes = packet(&[mac, 0x10, ci, 0]);
        let frame = m_bus_parser::decode_bytes(&bytes, &DecodeOptions::default()).unwrap();
        frame
            .assess_oms_5_0_1()
            .findings
            .into_iter()
            .find(|f| f.rule == rule)
            .map(|f| f.status.as_str())
    };
    for ci in [
        0x50, 0x51, 0x52, 0x54, 0x70, 0x71, 0xb8, 0xbb, 0xbd, 0xbe, 0xbf, 0xcf,
    ] {
        assert_eq!(status(0, ci, "CI on OMS LPWAN"), Some("failed"), "{ci:02x}");
    }
    assert_eq!(status(0, 0x66, "CI on OMS LPWAN"), Some("passed"));
    assert_eq!(status(0, 0x58, "CI on OMS LPWAN"), None);
    for (mac, ci, expected) in [
        (0, 0x66, "passed"),
        (0, 0x54, "failed"),
        (12, 0x66, "failed"),
        (13, 0x54, "passed"),
        (3, 0x66, "could_not_check"),
    ] {
        assert_eq!(status(mac, ci, "CI transmission direction"), Some(expected));
    }
}

#[test]
fn reassembled_lpwan_checks_the_application_ci_and_fragment_direction() {
    let fragment = |mac, id, flags, payload| {
        let mut body = vec![mac, 0x17, 0x08];
        for _ in 0..2 {
            body.extend([0x93, 0x15, 0x78, 0x56, 0x34, 0x12, 0x33, 0x03]);
        }
        body.extend([0x90, 2, id, flags, payload]);
        packet(&body)
    };
    let first = fragment(0, 1, 0x40, 0x70);
    for (last_mac, expected) in [(0, "passed"), (12, "could_not_check")] {
        let last = fragment(last_mac, 2, 0, 0x03);
        let output = m_bus_parser::decode_fragments(&[&first, &last], &Default::default()).unwrap();
        let report = output.assess_oms_5_0_1();
        for (rule, status) in [
            ("CI on OMS LPWAN", "failed"),
            ("CI transmission direction", expected),
        ] {
            let finding = report.findings.iter().find(|f| f.rule == rule).unwrap();
            assert_eq!(finding.status.as_str(), status, "{rule}");
        }
    }
}

#[test]
fn mac_fields_and_llc_flags_reject_invalid_values() {
    for (data, rule) in [
        (&[0x49, 2][..], "LPWAN MAC acknowledge access"),
        (&[0x20, 0x41, 1], "LPWAN MAC derivation counter protection"),
        (&[0x28, 1, 1], "LPWAN MAC block frame type"),
        (&[0x20, 1, 14], "LPWAN MAC block identifiers"),
        (
            &[0x0d, 0x44, 0xa7, 0x3d, 0x78, 0x56, 0x34, 0x12, 0x15, 3],
            "LPWAN LLC addressing",
        ),
        (&[0, 0x20], "LPWAN LLC control bits"),
        (&[0, 0x10], "LPWAN upper layer presence"),
        (&[0, 0x00, 0x78], "LPWAN upper layer presence"),
        (&[1, 0], "LPWAN MAC response body"),
    ] {
        let bytes = packet(data);
        let frame = m_bus_parser::decode_bytes(&bytes, &DecodeOptions::default()).unwrap();
        assert!(
            frame
                .assess_oms_5_0_1()
                .findings
                .iter()
                .any(|f| f.rule == rule && f.status.as_str() == "failed"),
            "{rule}"
        );
    }
}

#[test]
fn mac_management_fields_use_assigned_encodings() {
    for (block, valid) in [
        (&[0x11, 0x40][..], true),
        (&[0x11, 0x80], false),
        (&[0x15, 0x15], true),
        (&[0x15, 0x09], false),
        (&[0x25, 0x04, 0x1f], true),
        (&[0x25, 0x04, 0x80], false),
        (&[0x16, 0x8c], true),
        (&[0x16, 0x10], false),
        (&[0xa1, 1, 0, 23], true),
        (&[0xa1, 1, 1, 23], false),
        (&[0xb3, 1, 15, 15, 31], true),
        (&[0xb3, 1, 15, 15, 32], false),
        (&[0xb0, 1, 255, 0, 3], true),
        (&[0xb0, 1, 255, 1, 3], false),
    ] {
        let mut data = vec![0x20, block.len() as u8];
        data.extend_from_slice(block);
        let output = m_bus_parser::decode_bytes(&packet(&data), &Default::default()).unwrap();
        let result = output
            .assess_oms_5_0_1()
            .findings
            .into_iter()
            .find(|f| f.rule == "LPWAN MAC block values")
            .unwrap();
        assert_eq!(result.status.as_str() == "passed", valid, "{block:02X?}");
    }
}

#[test]
fn malformed_mac_fields_do_not_read_past_the_frame() {
    let mut frame = hex::decode(MSNR).unwrap();
    frame[1] ^= 1;
    assert!(!has_mac_crc(&frame));
    for data in [&[0x20, 1], &[0, 2], &[0x40, 0x80], &[0x20, 0x2f]] {
        assert!(LpwanHeader::parse(&packet(data)).is_err());
    }
}

#[test]
fn independent_mac_frames_produce_ordered_reports() {
    let frames = m_bus_parser::output::decode_capture_hex(
        &[MSNR, MACK, MCMD_REQ, MRSP].join("\n"),
        &Default::default(),
    )
    .unwrap();
    let m_bus_parser::output::FragmentOutput::Multiple(frames) = frames else {
        panic!("expected four frames")
    };
    assert_eq!(frames.len(), 4);
    assert!(render_oms_capture(&frames, OmsFormat::Json, Some(3), true)
        .unwrap()
        .contains("LPWAN MAC response body"));
}

#[test]
fn published_mac_commands_and_response_authenticate_with_the_independent_mac_key() {
    let key: [u8; 16] = core::array::from_fn(|i| 0x10 + i as u8);
    for input in [MCMD, MCMD_REQ, MRSP] {
        let mut frame = decode_hex(input, &Default::default()).unwrap();
        frame.authenticate_lpwan_mac(&key, None).unwrap();
        let body = frame.lpwan.as_ref().unwrap().body.as_ref().unwrap();
        assert!(body.authenticated);
        assert_eq!(body.blocks[0].id, 0);
        assert!(frame
            .assess_oms_5_0_1()
            .findings
            .iter()
            .any(|f| f.rule == "LPWAN MAC authentication" && f.status.as_str() == "passed"));
        assert!(frame.authenticate_lpwan_mac(&[0; 16], None).is_err());
        assert!(frame.lpwan.unwrap().body.unwrap().blocks.is_empty());
    }
}

#[test]
fn authenticated_command_exchange_checks_counters_and_block_ids() {
    let key = core::array::from_fn(|i| 0x10 + i as u8);
    let mut frames = [MCMD_REQ, MRSP].map(|data| decode_hex(data, &Default::default()).unwrap());
    for frame in &mut frames {
        frame.authenticate_lpwan_mac(&key, None).unwrap();
    }
    let report = render_oms_capture(&frames, OmsFormat::Json, Some(1), true).unwrap();
    let report: serde_json::Value = serde_json::from_str(&report).unwrap();
    for rule in [
        "LPWAN MAC response counter",
        "LPWAN MAC response blocks",
        "LPWAN MAC response values",
    ] {
        assert!(report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["rule"] == rule && f["status"] == "passed"));
    }
    let frame =
        m_bus_parser::decode_bytes(&packet(&[0x20, 2, 0x10, 0]), &Default::default()).unwrap();
    assert!(frame
        .assess_oms_5_0_1()
        .findings
        .iter()
        .any(|f| f.rule == "LPWAN MAC block protection" && f.status.as_str() == "failed"));
}

#[test]
fn downlink_checks_the_llc_sender_independently_of_the_receiver() {
    for (flags, addresses, expected_sender, expected_device) in [
        (
            0x06,
            "A73D7856341215FFA73D112233441507",
            Some("failed"),
            "passed",
        ),
        (0x04, "A73D1122334415FF", None, "not_applicable"),
    ] {
        let mut bytes = vec![0x0d, flags];
        bytes.extend(hex::decode(addresses).unwrap());
        let frame = m_bus_parser::decode_bytes(&packet(&bytes), &DecodeOptions::default()).unwrap();
        let report = frame.assess_oms_5_0_1();
        let status = |name| {
            report
                .findings
                .iter()
                .find(|row| row.rule == name)
                .map(|row| row.status.as_str())
        };
        assert_eq!(status("Wireless sender device type"), expected_sender);
        assert_eq!(status("Device type in scope"), Some(expected_device));
    }
}
