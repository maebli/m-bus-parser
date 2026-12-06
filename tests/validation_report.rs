#![cfg(feature = "std")]
#![allow(clippy::unwrap_used, clippy::indexing_slicing)]

use m_bus_parser::output::{render_oms_capture, OmsFormat};
use m_bus_parser::{decode_hex, DecodeOptions};
use serde_json::Value;

fn report(input: &str) -> Value {
    let frame = decode_hex(input, &DecodeOptions::default()).unwrap();
    let json = render_oms_capture(&[frame], OmsFormat::ValidationJson, None, false).unwrap();
    serde_json::from_str(&json).unwrap()
}

fn finding<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["rule"] == name)
        .unwrap()
}

#[test]
fn record_failure_keeps_the_frame_result_and_record_offset() {
    let report = report("164493157856341233038C00117A1100000001132A0413");
    assert_eq!(
        finding(&report, "Wireless frame length")["status"],
        "passed"
    );
    assert_eq!(
        finding(&report, "Wireless CRC")["status"],
        "could_not_check"
    );
    let ci = finding(&report, "Outer CI field");
    assert_eq!(ci["proof"], "oms-ci");
    assert!(ci["source_url"].is_string());
    let record = finding(&report, "Application decoding");
    assert_eq!(record["status"], "failed");
    assert_eq!(record["offset_start"], 3);
}

#[test]
fn wired_integrity_and_oms_counts_are_reported_together() {
    let report = report("1040FF3F16");
    assert_eq!(finding(&report, "Wired checksum")["status"], "passed");
    assert_eq!(
        finding(&report, "Transport authentication")["status"],
        "not_applicable"
    );
    let rows = report["findings"].as_array().unwrap();
    assert!(rows.iter().any(|row| row["group"] == "OMS"));
    assert_eq!(
        report["assessed"].as_u64().unwrap() as usize,
        rows.iter()
            .filter(|row| matches!(row["status"].as_str(), Some("passed" | "failed")))
            .count()
    );
}

#[test]
fn format_a_block_crcs_are_checked_when_present() {
    let data = hex::decode("164493157856341233038C00117A1100000002FD170000").unwrap();
    let (header, payload) = data.split_at(10);
    let mut wire = Vec::new();
    for block in [header, payload] {
        wire.extend_from_slice(block);
        wire.extend_from_slice(&wireless_mbus_link_layer::crc16_en13757(block).to_be_bytes());
    }
    let complete = report(&hex::encode(&wire));
    let crc = finding(&complete, "Wireless CRC");
    assert_eq!(crc["status"], "passed");
    assert_eq!(crc["proof"], "format-a");

    wire.truncate(wire.len() - 2);
    let incomplete = report(&hex::encode(&wire));
    let crc = finding(&incomplete, "Wireless CRC");
    assert_eq!(crc["status"], "could_not_check");
    assert!(crc.get("proof").is_none());
}

#[test]
fn meter_tag_verdict_uses_the_meter_assignment_and_record_context() {
    for (telegram, expected) in [
        ("114493157856341233027A0100000001132A", "failed"),
        ("114493157856341233037A0100000001132A", "passed"),
        (
            "134493157856341233077A0100000082046C8111",
            "could_not_check",
        ),
    ] {
        let output = report(telegram);
        let tag = finding(&output, "Tag for device type");
        assert_eq!(tag["status"], expected, "{telegram}");
        assert_eq!(tag["record_number"], 1);
        assert!(tag.get("proof").is_none());
    }
}

#[test]
fn device_type_verdict_distinguishes_sender_and_application_addresses() {
    for (telegram, device, separate_sender) in [
        (
            "114493157856341233017A0100000001132A",
            "not_applicable",
            None,
        ),
        ("114493157856341233407A0100000001132A", "failed", None),
        ("115393157856341233FF7A0100000001132A", "failed", None),
        (
            "195393157856341233FF5B78563412931533070100000001032A",
            "passed",
            Some("failed"),
        ),
        (
            "195393157856341233315B78563412931533FF0100000001032A",
            "not_applicable",
            Some("passed"),
        ),
        (
            "195393157856341233315B78563412931533400100000001032A",
            "failed",
            Some("passed"),
        ),
        (
            "194493157856341233377278563412931533FF0100000001132A",
            "failed",
            Some("passed"),
        ),
    ] {
        let output = report(telegram);
        assert_eq!(
            finding(&output, "Device type in scope")["status"],
            device,
            "{telegram}"
        );
        let sender = output["findings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["rule"] == "Wireless sender device type");
        assert_eq!(
            sender.and_then(|row| row["status"].as_str()),
            separate_sender,
            "{telegram}"
        );
    }
}

#[test]
fn unmapped_readings_can_prove_a_duplicate_without_a_tag_name() {
    for (records, duplicate) in [
        ("01FD630101FD6302", true),
        ("01FD630102FD630200", true),
        ("01FD630111FD6302", false),
        ("01FD630141FD6302", false),
        ("01FD630101FD6402", false),
        ("8100FD6301818000FD6302", true),
        ("01FD63018100FD6302", false),
        ("8110FD63018120FD6302", false),
        ("01FD63018140FD6302", false),
    ] {
        let body = format!("4493157856341233077A01000000{records}");
        let output = report(&format!("{:02X}{body}", body.len() / 2));
        let repeated = output["findings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["rule"] == "Duplicate M-Bus data point");
        assert_eq!(
            repeated.map(|row| (row["status"].as_str(), row["record_number"].as_u64())),
            duplicate.then_some((Some("failed"), Some(2))),
            "{records}"
        );
    }
}
