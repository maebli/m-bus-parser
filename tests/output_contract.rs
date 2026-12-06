#![cfg(feature = "std")]
#![allow(clippy::unwrap_used)]

use std::str::FromStr;

use m_bus_parser::{
    decode_hex, render_hex, DecodeOptions, OutputError, OutputFormat, RenderOptions,
};

const WIRED_FRAME: &str = concat!(
    "68 3D 3D 68 08 01 72 00 51 20 02 82 4D 02 04 00 88 00 00 ",
    "04 07 00 00 00 00 0C 15 03 00 00 00 0B 2E 00 00 00 0B 3B ",
    "00 00 00 0A 5A 88 12 0A 5E 16 05 0B 61 23 77 00 02 6C ",
    "8C 11 02 27 37 0D 0F 60 00 67 16"
);

#[test]
fn canonical_json_has_a_versioned_stable_root() {
    let rendered = render_hex(WIRED_FRAME, OutputFormat::Json, &RenderOptions::default()).unwrap();
    let value: serde_json::Value = serde_json::from_str(&rendered).unwrap();
    let object = value.as_object().unwrap();

    for field in [
        "schema_version",
        "decode_state",
        "protocol",
        "frame",
        "meter",
        "transport",
        "security",
        "records",
        "raw",
        "diagnostics",
        "enrichment",
    ] {
        assert!(
            object.contains_key(field),
            "missing canonical field {field}"
        );
    }
    assert_eq!(value["schema_version"], 3);
    assert_eq!(value["protocol"], "wired");
    assert!(!object.contains_key("summary"));
    assert_eq!(
        value["frame"]["function"],
        "RSP_UD (ACD: false, DFC: false)"
    );
    assert_eq!(value["records"][2]["function"], "Instantaneous value");
    assert_eq!(value["records"][3]["quantities"][0], "Volume flow");
    assert_eq!(value["records"][4]["quantities"][0], "Flow temperature");
    assert_eq!(value["records"][2]["data_coding"], "6-digit BCD");
    assert_eq!(value["records"][9]["function"], "Manufacturer specific");
    assert_eq!(value["records"][2]["unit"], "W");
    assert!(value["records"][2]["unit"].is_string());
    assert_eq!(value["records"][3]["unit"], "m3.h-1");

    let first_record = value["records"][0].as_object().unwrap();
    let first_value = first_record["value"].as_object().unwrap();
    assert_eq!(first_value["kind"], "decimal");
    assert_eq!(first_value["value"], "0");
    assert_eq!(
        first_value.len(),
        2,
        "record values must not repeat derived data"
    );
    for duplicate in [
        "display",
        "decimal",
        "significand",
        "number",
        "scale_power10",
        "offset_power10",
        "precision",
        "raw_hex",
    ] {
        assert!(
            !first_value.contains_key(duplicate),
            "duplicate value field {duplicate}"
        );
    }
    assert_eq!(first_record["data_hex"], "00 00 00 00");
    assert!(!first_record.contains_key("record_hex"));
    assert_eq!(value["records"][7]["value"]["value"], "2012-01-12");
}

#[test]
fn manufacturer_metadata_wraps_only_when_it_exceeds_the_table_width() {
    let metadata = "  Manufacturer specific · S/T/U 0/0/0";
    let exact_width = metadata.chars().count();
    for (width, expected) in [
        (exact_width, metadata),
        (exact_width - 1, "  Manufacturer specific\n  S/T/U 0/0/0"),
    ] {
        let options = RenderOptions {
            table_width: Some(width),
            ..RenderOptions::default()
        };
        let table = render_hex(WIRED_FRAME, OutputFormat::Table, &options).unwrap();
        let (_, tail) = table
            .split_once("#9  Manufacturer data: 2 bytes\n")
            .unwrap();
        let (actual, _) = tail.split_once("\n  Raw: 0F 60 00").unwrap();
        assert_eq!(actual, expected);
    }
}

#[test]
fn enrichment_is_optional_without_changing_the_schema() {
    let decoded = decode_hex(
        WIRED_FRAME,
        &DecodeOptions {
            key: None,
            include_enrichment: false,
        },
    )
    .unwrap();
    let value = serde_json::to_value(decoded).unwrap();
    assert_eq!(value["schema_version"], 3);
    assert!(value.get("enrichment").is_none());
}

#[test]
fn formats_and_compatibility_aliases_share_one_parser() {
    assert_eq!(OutputFormat::from_str("yml").unwrap(), OutputFormat::Yaml);
    assert_eq!(
        OutputFormat::from_str("table_format").unwrap(),
        OutputFormat::Table
    );
    assert_eq!(
        OutputFormat::from_str("hexview").unwrap(),
        OutputFormat::Annotated
    );

    let csv = render_hex(WIRED_FRAME, OutputFormat::Csv, &RenderOptions::default()).unwrap();
    assert!(csv.starts_with("schema_version,protocol,frame_kind"));
    assert_eq!(
        csv.lines().count(),
        2,
        "one input frame must produce one CSV data row"
    );
    assert!(csv.lines().next().unwrap().contains("record_0_value"));
    for duplicate in [
        "value_decimal",
        "raw_value",
        "scale_power10",
        "offset_power10",
        "record_hex",
    ] {
        assert!(!csv.lines().next().unwrap().contains(duplicate));
    }
    assert!(csv.contains("Instantaneous value"));
    assert!(csv.contains("Volume flow"));
    assert!(csv.contains("6-digit BCD"));

    let yaml = render_hex(WIRED_FRAME, OutputFormat::Yaml, &RenderOptions::default()).unwrap();
    let yaml_value: serde_norway::Value = serde_norway::from_str(&yaml).unwrap();
    assert_eq!(yaml_value["records"][3]["quantities"][0], "Volume flow");
    assert_eq!(yaml_value["records"][3]["unit"], "m3.h-1");
}

#[test]
fn mermaid_restores_semantic_color_and_grouping() {
    let diagram = render_hex(
        WIRED_FRAME,
        OutputFormat::Mermaid,
        &RenderOptions::default(),
    )
    .unwrap();

    assert!(diagram.contains("subgraph FRAME_SG"));
    assert!(diagram.contains("subgraph RECORDS_SG"));
    assert!(diagram.contains("classDef frame"));
    assert!(diagram.contains("classDef record0"));
    assert!(diagram.contains("class R0 record0"));
}

#[test]
fn typed_errors_have_stable_codes_and_offsets() {
    let error = decode_hex("68,3Z", &DecodeOptions::default()).unwrap_err();
    assert_eq!(error.code(), "input.invalid_hex");
    assert_eq!(error.layer(), "input");
    assert!(error.byte_offset().is_some());

    let error = OutputFormat::from_str("html").unwrap_err();
    assert_eq!(error.code(), "format.unsupported");

    let invalid_frame = decode_hex("0102", &DecodeOptions::default()).unwrap_err();
    assert!(matches!(invalid_frame, OutputError::InvalidFrame { .. }));
    assert_eq!(invalid_frame.code(), "frame.invalid");
}

#[test]
fn gwf_water_tail_uses_the_inner_meter_identity() {
    let frame = "2044E61E46441510020E7278563412E61E3C07010000000413DC690D000F0120E3";
    let output = decode_hex(frame, &DecodeOptions::default()).unwrap();
    let record = output.records.last().unwrap();
    let table = render_hex(frame, OutputFormat::Table, &RenderOptions::default()).unwrap();
    assert!(table.contains("power mode: 1 · Saving"));
    assert!(table.contains("battery life: 14 a"));
    assert_eq!(record.data_hex, "01 20 E3");
    let fields = &record.manufacturer_fields;
    assert_eq!(fields[0].labels, ["Low battery"]);
    assert_eq!(fields[1].labels, ["Saving"]);
    assert_eq!(
        (fields[2].value.as_str(), fields[2].unit.as_str()),
        ("14", "a")
    );
}

#[test]
fn unrecognized_gwf_payloads_keep_the_raw_tail() {
    for (version, tail) in [("21", "0120E3"), ("3C", "0220E3"), ("3C", "0120")] {
        let body = format!("44E61E78563412{version}077A010000000F{tail}");
        let frame = format!("{:02X}{body}", body.len() / 2);
        let parsed = decode_hex(&frame, &DecodeOptions::default()).unwrap();
        let record = parsed.records.last().unwrap();
        assert!(record.manufacturer_fields.is_empty());
        assert_eq!(record.data_hex.replace(' ', ""), tail);
    }
}

#[test]
fn a_single_wired_packet_decodes_like_a_standalone_frame() {
    let packet = m_bus_parser::decode_hex_bytes(WIRED_FRAME).unwrap();
    let options = DecodeOptions::default();
    let capture = m_bus_parser::decode_fragment_frames(&[&packet], &options).unwrap();
    let frame = m_bus_parser::decode_bytes(&packet, &options).unwrap();
    assert_eq!(
        serde_json::to_value(capture).unwrap(),
        serde_json::to_value(frame).unwrap()
    );
    assert!(m_bus_parser::decode_fragment_frames(&[], &options).is_err());
}

#[test]
fn a_complete_wireless_frame_with_length_e5_is_not_a_wired_ack() {
    use m_bus_parser::annotate::{annotate_frame, SegmentKind};
    use m_bus_parser::{decode_bytes, render_bytes, WiredFrame};
    use wireless_mbus_link_layer::crc16_en13757;

    let mut wireless = vec![
        0xE5, 0x44, 0x93, 0x15, 0x78, 0x56, 0x34, 0x12, 0x33, 0x03, 0x78, 0x01, 0x13, 0x2A,
    ];
    wireless.resize(0xE6, 0x2F);

    let mut format_a = Vec::new();
    let (header, payload) = wireless.split_at(10);
    for block in std::iter::once(header).chain(payload.chunks(16)) {
        format_a.extend_from_slice(block);
        format_a.extend(crc16_en13757(block).to_be_bytes());
    }

    for frame in [&wireless, &format_a] {
        let decoded = decode_bytes(frame, &DecodeOptions::default()).unwrap();
        assert_eq!(decoded.protocol, "wireless");
        assert_eq!(decoded.records.len(), 1);

        let annotation = annotate_frame(frame).unwrap();
        assert_eq!(annotation.first().unwrap().kind, SegmentKind::LField);
        assert_eq!(annotation.last().unwrap().end, frame.len());

        let xml = render_bytes(frame, OutputFormat::Xml, &RenderOptions::default()).unwrap();
        assert!(xml.contains("<Id>12345678</Id>"));
        assert!(xml.contains("<DataRecord id=\"0\">"));
    }

    assert!(matches!(
        WiredFrame::try_from(wireless.as_slice()),
        Ok(WiredFrame::SingleCharacter { character: 0xE5 })
    ));
    let ack = decode_bytes(&[0xE5], &DecodeOptions::default()).unwrap();
    assert_eq!(ack.protocol, "wired");
    assert_eq!(ack.frame.kind, "single_character");
    let annotation = annotate_frame(&[0xE5]).unwrap();
    assert_eq!(annotation.first().unwrap().kind, SegmentKind::StartByte);
    assert_eq!(annotation.last().unwrap().end, 1);
}

#[test]
fn a_wired_ack_still_starts_a_wired_capture_stream() {
    use m_bus_parser::{output::FragmentOutput, render_bytes};

    let capture = [0xE5, 0x10, 0x40, 0x01, 0x41, 0x16];
    let decoded = m_bus_parser::decode_capture_bytes(&capture, &DecodeOptions::default()).unwrap();
    assert!(matches!(
        &decoded,
        FragmentOutput::Multiple(frames)
            if frames.iter().map(|frame| frame.frame.kind.as_str()).eq(["single_character", "short"])
    ));
    let options = RenderOptions::default();
    let json = render_bytes(&capture, OutputFormat::Json, &options).unwrap();
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&json).unwrap(),
        serde_json::to_value(decoded).unwrap()
    );

    let (ack, short) = capture.split_at(1);
    let annotated = render_bytes(&capture, OutputFormat::AnnotatedText, &options).unwrap();
    let ack = render_bytes(ack, OutputFormat::AnnotatedText, &options).unwrap();
    let short = render_bytes(short, OutputFormat::AnnotatedText, &options).unwrap();
    assert!(annotated.starts_with(&ack));
    assert!(annotated.ends_with(&short));
}
