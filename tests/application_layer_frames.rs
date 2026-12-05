#![allow(clippy::panic, clippy::unwrap_used)]

use m_bus_parser::user_data::{
    data_information::DataType, data_record::DataRecord, parse_application_layer,
    parse_data_records_with_header, value_information::ValueLabel, UserDataBlock,
};
use m_bus_parser::{mbus_data::MbusData, WiredFrame};

#[test]
fn select_slave_decodes_libmbus_frames_with_either_frame_count_bit() {
    for (frame, mask) in [
        ("680B0B6873FD5201104914105701069E16", "1449100110570106"),
        ("680B0B6873FD5278F6F412FFFF01FF3416", "12F4F678FFFF01FF"),
        ("680B0B6873FD52FFFFFFFFFFFFFFFFBA16", "FFFFFFFFFFFFFFFF"),
        ("680B0B6873FD52010000002D2C00072316", "000000012D2C0007"),
    ] {
        let bytes = hex::decode(frame).unwrap();
        for control in [0x53, 0x73] {
            let mut bytes = bytes.clone();
            bytes[4] = control;
            bytes[15] = bytes[4..15]
                .iter()
                .fold(0u8, |sum, byte| sum.wrapping_add(*byte));
            let parsed = MbusData::<WiredFrame>::try_from(bytes.as_slice()).unwrap();
            assert_eq!(parsed.application_error, None);
            assert!(parsed.data_records.is_none());
            let Some(UserDataBlock::SelectSlave { secondary_address }) = parsed.user_data else {
                panic!("expected a slave selection");
            };
            assert_eq!(secondary_address.to_string(), mask);
        }
    }
}

#[test]
fn send_data_wired_frame_exposes_the_primary_address_write() {
    for bytes in [
        [
            0x68, 0x06, 0x06, 0x68, 0x53, 0xFE, 0x51, 0x01, 0x7A, 0x08, 0x25, 0x16,
        ],
        [
            0x68, 0x06, 0x06, 0x68, 0x73, 0xFE, 0x51, 0x01, 0x7A, 0x08, 0x45, 0x16,
        ],
    ] {
        let parsed = MbusData::<WiredFrame>::try_from(bytes.as_slice()).unwrap();
        assert_eq!(parsed.application_error, None);
        assert!(matches!(
            parsed.user_data,
            Some(UserDataBlock::VariableDataStructureWithoutTplHeader { .. })
        ));

        let records = parsed
            .data_records
            .unwrap()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].raw_bytes(), &[0x01, 0x7A, 0x08]);
        assert_eq!(records[0].value(), Some(&DataType::Number(8.0)));
    }
}

#[test]
fn vif_7d_does_not_interrupt_wired_frame_record_iteration() {
    // Issue #143: the benchmark fixture with the second VIF changed to 0x7D
    // and the checksum corrected.
    let bytes = hex::decode(
        "683C3C680808727803491177040E160A0000000C7878034911047D31D40000426C0000441300000000046D0B0BCD130227000009FD0E0209FD0F060F000175133D16",
    )
    .unwrap();
    let parsed = MbusData::<WiredFrame>::try_from(bytes.as_slice()).unwrap();
    let records = parsed
        .data_records
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();

    assert_eq!(records.len(), 9);
    let record = records.get(1).unwrap();
    assert_eq!(record.raw_bytes(), &[0x04, 0x7D, 0x31, 0xD4, 0x00, 0x00]);
    assert_eq!(record.value(), Some(&DataType::Number(54321.0)));
    let information = record.value_information().unwrap();
    assert_eq!(information.labels().count(), 0);
    assert_eq!(information.units().count(), 0);
    assert!(records
        .get(2)
        .unwrap()
        .value_information()
        .unwrap()
        .has_label(ValueLabel::Date));
    assert_eq!(
        records.last().unwrap().value(),
        Some(&DataType::ManufacturerSpecific(&[0x00, 0x01, 0x75, 0x13]))
    );
}

#[test]
fn test_lsb_frame() {
    let lsb_frame: &[u8] = &[
        0x68, 0x64, 0x64, 0x68, 0x8, 0x7f, 0x76, 0x9, 0x67, 0x1, 0x6, 0x0, 0x0, 0x51, 0x4, 0x50,
        0x0, 0x0, 0x0, 0x2, 0x6c, 0x38, 0x1c, 0xc, 0xf, 0x0, 0x80, 0x87, 0x32, 0x8c, 0x20, 0xf,
        0x0, 0x0, 0x0, 0x0, 0xc, 0x14, 0x13, 0x32, 0x82, 0x58, 0xbc, 0x10, 0x15, 0x0, 0x25, 0x81,
        0x25, 0x8c, 0x20, 0x13, 0x0, 0x0, 0x0, 0x0, 0x8c, 0x30, 0x13, 0x0, 0x0, 0x1, 0x61, 0x8c,
        0x40, 0x13, 0x0, 0x0, 0x16, 0x88, 0xa, 0x3c, 0x1, 0x10, 0xa, 0x2d, 0x0, 0x80, 0xa, 0x5a,
        0x7, 0x18, 0xa, 0x5e, 0x6, 0x53, 0xc, 0x22, 0x0, 0x16, 0x7, 0x26, 0x3c, 0x22, 0x0, 0x0,
        0x33, 0x81, 0x4, 0x7e, 0x0, 0x0, 0x67, 0xc, 0xc, 0x16,
    ];
    let non_lsb_frame: &[u8] = &[
        0x68, 0xc7, 0xc7, 0x68, 0x8, 0x38, 0x72, 0x56, 0x73, 0x23, 0x72, 0x2d, 0x2c, 0x34, 0x4,
        0x87, 0x0, 0x0, 0x0, 0x4, 0xf, 0x7f, 0x1c, 0x1, 0x0, 0x4, 0xff, 0x7, 0x8a, 0xad, 0x8, 0x0,
        0x4, 0xff, 0x8, 0x6, 0xfe, 0x5, 0x0, 0x4, 0x14, 0x4e, 0x55, 0xb, 0x0, 0x84, 0x40, 0x14,
        0x0, 0x0, 0x0, 0x0, 0x84, 0x80, 0x40, 0x14, 0x0, 0x0, 0x0, 0x0, 0x4, 0x22, 0x76, 0x7f, 0x0,
        0x0, 0x34, 0x22, 0x8b, 0x2c, 0x0, 0x0, 0x2, 0x59, 0x61, 0x1b, 0x2, 0x5d, 0x5f, 0x10, 0x2,
        0x61, 0x2, 0xb, 0x4, 0x2d, 0x55, 0x0, 0x0, 0x0, 0x14, 0x2d, 0x83, 0x0, 0x0, 0x0, 0x4, 0x3b,
        0x6, 0x1, 0x0, 0x0, 0x14, 0x3b, 0xaa, 0x1, 0x0, 0x0, 0x4, 0xff, 0x22, 0x0, 0x0, 0x0, 0x0,
        0x4, 0x6d, 0x6, 0x2c, 0x1f, 0x3a, 0x44, 0xf, 0xcf, 0x11, 0x1, 0x0, 0x44, 0xff, 0x7, 0xb,
        0x69, 0x8, 0x0, 0x44, 0xff, 0x8, 0x54, 0xd3, 0x5, 0x0, 0x44, 0x14, 0x11, 0xf3, 0xa, 0x0,
        0xc4, 0x40, 0x14, 0x0, 0x0, 0x0, 0x0, 0xc4, 0x80, 0x40, 0x14, 0x0, 0x0, 0x0, 0x0, 0x54,
        0x2d, 0x3a, 0x0, 0x0, 0x0, 0x54, 0x3b, 0x28, 0x1, 0x0, 0x0, 0x42, 0x6c, 0x1, 0x3a, 0x2,
        0xff, 0x1a, 0x1, 0x1a, 0xc, 0x78, 0x56, 0x73, 0x23, 0x72, 0x4, 0xff, 0x16, 0xe6, 0x84,
        0x1e, 0x0, 0x4, 0xff, 0x17, 0xc1, 0xd5, 0xb4, 0x0, 0x12, 0x16,
    ];

    let frames = [
        (lsb_frame, 9670106, Some(DataType::Number(808732.0))),
        (non_lsb_frame, 72237356, Some(DataType::Number(568714.0))),
    ];

    for (frame, expected_iden_nr, data_record_value) in frames {
        let frame = WiredFrame::try_from(frame).unwrap();

        if let WiredFrame::LongFrame {
            function: _,
            address: _,
            data,
        } = frame
        {
            let user_data_block = parse_application_layer(data).unwrap();
            if let UserDataBlock::VariableDataStructureWithLongTplHeader {
                long_tpl_header: fixed_data_header,
                variable_data_block,
                ..
            } = user_data_block
            {
                assert_eq!(
                    fixed_data_header.identification_number.number,
                    expected_iden_nr
                );

                let data_records: Result<Vec<_>, _> =
                    parse_data_records_with_header(variable_data_block, &fixed_data_header)
                        .collect();
                let data_records = data_records.unwrap();
                assert_eq!(
                    data_records.get(1).unwrap().value(),
                    data_record_value.as_ref()
                );
            } else {
                panic!("UserDataBlock is not a variable data structure");
            }
        } else {
            panic!("Frame is not a long frame");
        }
    }
}

#[test]
fn test_manufacturer_specific_data() {
    let manufacturer_specific_data_frame: &[u8] = &[
        0x68, 0x55, 0x55, 0x68, 0x8, 0x1e, 0x72, 0x34, 0x35, 0x58, 0x12, 0x92, 0x26, 0x18, 0x4,
        0x14, 0x0, 0x0, 0x0, 0xc, 0x78, 0x34, 0x35, 0x58, 0x12, 0x4, 0xe, 0x57, 0x64, 0x3, 0x0,
        0xc, 0x14, 0x73, 0x58, 0x44, 0x0, 0xb, 0x2d, 0x6, 0x0, 0x0, 0xb, 0x3b, 0x55, 0x0, 0x0, 0xa,
        0x5a, 0x87, 0x6, 0xa, 0x5e, 0x77, 0x5, 0xb, 0x61, 0x1, 0x11, 0x0, 0x4, 0x6d, 0x10, 0x2,
        0x4, 0x3c, 0x2, 0x27, 0x79, 0x11, 0x9, 0xfd, 0xe, 0x6, 0x9, 0xfd, 0xf, 0x6, 0x8c, 0xc0,
        0x0, 0x15, 0x71, 0x25, 0x0, 0x0, 0xf, 0x0, 0x0, 0x86, 0x16,
    ];

    let frame = WiredFrame::try_from(manufacturer_specific_data_frame).unwrap();

    if let WiredFrame::LongFrame {
        function: _,
        address: _,
        data,
    } = frame
    {
        let user_data_block = parse_application_layer(data).unwrap();
        if let UserDataBlock::VariableDataStructureWithLongTplHeader {
            long_tpl_header: fixed_data_header,
            variable_data_block,
            ..
        } = user_data_block
        {
            let data_records: Result<Vec<_>, _> =
                parse_data_records_with_header(variable_data_block, &fixed_data_header).collect();
            let mut data_records = data_records.unwrap();

            assert_eq!(data_records.len(), 14);

            assert_eq!(
                data_records.pop().unwrap().data.value,
                Some(DataType::ManufacturerSpecific(&[0, 0]))
            );
            assert_eq!(
                data_records.pop().unwrap().data.value,
                Some(DataType::Number(2571.0))
            );
        }
    }
}

#[test]
fn real32bit() {
    let real32bit: &[u8] = &[
        0x68, 0xa7, 0xa7, 0x68, 0x8, 0x4d, 0x72, 0x82, 0x4, 0x75, 0x30, 0xee, 0x4d, 0x19, 0x4,
        0xc2, 0x0, 0x0, 0x0, 0x4, 0xe, 0x1b, 0xe, 0x0, 0x0, 0x84, 0xa, 0xe, 0x4c, 0x6, 0x0, 0x0,
        0x4, 0x13, 0x7, 0x81, 0x0, 0x0, 0x84, 0xa, 0x13, 0x9d, 0x37, 0x0, 0x0, 0xb, 0xfd, 0xf, 0x0,
        0x7, 0x1, 0xa, 0xfd, 0xd, 0x0, 0x11, 0x8c, 0x40, 0x79, 0x1, 0x0, 0x0, 0x0, 0x84, 0x40,
        0x14, 0x31, 0x5, 0x0, 0x0, 0x84, 0x4a, 0x14, 0xfd, 0x4, 0x0, 0x0, 0x8c, 0x80, 0x40, 0x79,
        0x2, 0x0, 0x0, 0x0, 0x84, 0x80, 0x40, 0x14, 0x27, 0x50, 0x0, 0x0, 0x84, 0x8a, 0x40, 0x14,
        0x8, 0x31, 0x0, 0x0, 0x5, 0xff, 0x1, 0xdf, 0xa3, 0xb1, 0x3e, 0x5, 0xff, 0x2, 0xa8, 0x59,
        0x6b, 0x3f, 0xc, 0x78, 0x82, 0x4, 0x75, 0x30, 0x4, 0x6d, 0x5, 0xb, 0x2f, 0x31, 0x82, 0xa,
        0x6c, 0xe1, 0xf1, 0x5, 0x5b, 0x40, 0x7a, 0x63, 0x42, 0x5, 0x5f, 0x80, 0xc3, 0x25, 0x42,
        0x5, 0x3e, 0x0, 0x0, 0x0, 0x0, 0x5, 0x2b, 0x0, 0x0, 0x0, 0x0, 0x1, 0xff, 0x2b, 0x0, 0x3,
        0x22, 0x17, 0x3b, 0x0, 0x2, 0xff, 0x2c, 0x0, 0x0, 0x1f, 0xa4, 0x16,
    ];

    let frame = WiredFrame::try_from(real32bit).unwrap();

    if let WiredFrame::LongFrame {
        function: _,
        address: _,
        data,
    } = frame
    {
        let user_data_block = parse_application_layer(data).unwrap();
        if let UserDataBlock::VariableDataStructureWithLongTplHeader {
            long_tpl_header: fixed_data_header,
            variable_data_block,
            ..
        } = user_data_block
        {
            let data_records: Result<Vec<DataRecord>, _> =
                parse_data_records_with_header(variable_data_block, &fixed_data_header).collect();
            let data_records = data_records.unwrap();

            assert_eq!(data_records.len(), 25);

            for data_record in data_records {
                let Some(value_information) = data_record.value_information() else {
                    continue;
                };

                if value_information.has_label(ValueLabel::ReturnTemperature) {
                    assert_eq!(data_record.value(), Some(&DataType::Number(41.44091796875)));
                }
                if value_information.has_label(ValueLabel::FlowTemperature) {
                    assert_eq!(
                        data_record.value(),
                        Some(&DataType::Number(56.869384765625))
                    );
                }
            }
        }
    }
}

fn legacy_variable_response(msb_first: bool) -> Vec<u8> {
    let mut response = if msb_first {
        vec![0x76, 0x12, 0x34, 0x56, 0x78, 0x40, 0x24]
    } else {
        vec![0x72, 0x78, 0x56, 0x34, 0x12, 0x24, 0x40]
    };
    response.extend_from_slice(&[1, 7, 0x10, 0, 0, 0]);
    for (dif, bytes) in [
        (0x02, &[0x2E, 0xFB][..]),
        (0x03, &[0x15, 0x31, 0x00][..]),
        (0x04, &[0x04, 0x03, 0x02, 0x01][..]),
        (0x06, &[0x01, 0x00, 0x00, 0x00, 0x00, 0xFF][..]),
        (0x07, &[0x03, 0x02, 0x01, 0x00, 0x00, 0x00, 0x10, 0x00][..]),
        (0x05, &[0x00, 0x00, 0xC0, 0x3F][..]),
        (0x0A, &[0x34, 0x12][..]),
        (0x0A, &[0x23, 0xF1][..]),
        (0x0D, &[0x2E, 0xFB][..]),
    ] {
        response.extend_from_slice(&[dif, 0x13]);
        if dif == 0x0D {
            response.push(0xE2);
        }
        if msb_first {
            response.extend(bytes.iter().rev());
        } else {
            response.extend_from_slice(bytes);
        }
    }
    response
}

#[cfg(feature = "std")]
#[test]
fn legacy_variable_text_uses_the_response_character_order() {
    use m_bus_parser::user_data::data_information::TextUnit;
    use m_bus_parser::{decode_bytes, render_hex, DecodeOptions, OutputFormat, RenderOptions};

    for (header, wire_text) in [
        ([0x72, 0x78, 0x56, 0x34, 0x12, 0x24, 0x40], b"ZbA"),
        ([0x76, 0x12, 0x34, 0x56, 0x78, 0x40, 0x24], b"AbZ"),
    ] {
        let mut application = header.to_vec();
        application.extend([1, 7, 0x10, 0, 0, 0, 0x0D, 0x13, 3]);
        application.extend(wire_text);
        let length = u8::try_from(application.len() + 2).unwrap();
        let mut frame = vec![0x68, length, length, 0x68, 0x08, 0x01];
        frame.extend(application);
        let checksum = frame.iter().skip(4).copied().fold(0, u8::wrapping_add);
        frame.extend([checksum, 0x16]);

        let parsed = MbusData::<WiredFrame>::try_from(frame.as_slice()).unwrap();
        let record = parsed.data_records.unwrap().next().unwrap().unwrap();
        assert!(record.raw_bytes().ends_with(wire_text));
        let Some(DataType::Text(text)) = record.value() else {
            panic!("expected a text field");
        };
        assert_eq!(text, "AbZ");
        assert_eq!(text, &TextUnit::new(b"ZbA"));
        assert_ne!(text, "AzB");
        assert_ne!(text, &TextUnit::new(b"AzB"));
        assert_eq!(text.to_string(), "AbZ");
        assert_eq!(serde_json::to_value(text).unwrap(), "AbZ");

        let structured = decode_bytes(&frame, &DecodeOptions::default()).unwrap();
        assert_eq!(
            structured
                .records
                .first()
                .and_then(|record| record.value.value.as_ref()),
            Some(&serde_json::Value::from("AbZ"))
        );
        let xml = render_hex(
            &hex::encode(frame),
            OutputFormat::Xml,
            &RenderOptions::default(),
        )
        .unwrap();
        assert!(xml.contains("<Value>AbZ</Value>"), "{xml}");
    }
}

#[test]
fn legacy_variable_manufacturer_uses_the_response_byte_order() {
    for msb_first in [false, true] {
        let application = legacy_variable_response(msb_first);
        let decoded = parse_application_layer(&application).unwrap();
        let UserDataBlock::VariableDataStructureWithLongTplHeader {
            long_tpl_header, ..
        } = decoded
        else {
            panic!("expected a variable response");
        };
        assert_eq!(
            long_tpl_header.manufacturer,
            m_bus_core::ManufacturerCode::from_id(0x4024)
        );
    }
}

#[test]
fn legacy_variable_field_order_is_preserved_by_both_frame_parsers() {
    for msb_first in [false, true] {
        let application = legacy_variable_response(msb_first);
        let length = u8::try_from(application.len() + 2).unwrap();
        let mut wired_bytes = vec![0x68, length, length, 0x68, 0x08, 0x01];
        wired_bytes.extend_from_slice(&application);
        let checksum = wired_bytes
            .get(4..)
            .unwrap()
            .iter()
            .fold(0u8, |sum, byte| sum.wrapping_add(*byte));
        wired_bytes.extend_from_slice(&[checksum, 0x16]);

        let length = u8::try_from(application.len() + 9).unwrap();
        let mut wireless_bytes = vec![length, 0x44, 0x24, 0x40, 0x78, 0x56, 0x34, 0x12, 1, 7];
        wireless_bytes.extend_from_slice(&application);

        let wired = MbusData::<WiredFrame>::try_from(wired_bytes.as_slice()).unwrap();
        let wireless =
            MbusData::<m_bus_parser::WirelessFrame>::try_from(wireless_bytes.as_slice()).unwrap();

        for (block, records, payload) in [
            (
                wired.user_data,
                wired.data_records,
                wired_bytes.get(6..6 + application.len()).unwrap(),
            ),
            (
                wireless.user_data,
                wireless.data_records,
                wireless_bytes.get(10..).unwrap(),
            ),
        ] {
            let Some(UserDataBlock::VariableDataStructureWithLongTplHeader {
                long_tpl_header, ..
            }) = block
            else {
                panic!("expected a variable response");
            };
            assert_eq!(u32::from(long_tpl_header.identification_number), 12345678);
            let expected = [
                -1234.0,
                12565.0,
                16_909_060.0,
                -1099511627775.0,
                4503599627436547.0,
                1.5,
                1234.0,
                -123.0,
                -1234.0,
            ];
            let mut records = records.unwrap();
            for number in expected {
                let start = records.consumed_bytes();
                let record = records.next().unwrap().unwrap();
                assert_eq!(record.value(), Some(&DataType::Number(number)));
                assert_eq!(
                    record.raw_bytes().as_ptr(),
                    payload.get(13 + start..).unwrap().as_ptr()
                );
            }
            assert_eq!(records.consumed_bytes(), application.len() - 13);
            assert!(records.next().is_none());
        }
    }
}

#[test]
#[cfg(feature = "std")]
fn byte_annotations_preserve_signed_bcd_across_legacy_modes() {
    use m_bus_parser::annotate::{annotate_frame, SegmentKind};

    let frames = [
        ("681313680801727856341224400107100000000A1323F13C16", false),
        ("681313680801761234567840240107100000000A13F1234016", true),
        ("0E442440785634120107780A1323F1", false),
    ];
    for (hex, msb_first) in frames {
        let bytes = hex::decode(hex).unwrap();
        let segments = annotate_frame(&bytes).unwrap();
        let payload = segments
            .iter()
            .find(|segment| segment.kind == SegmentKind::DataPayload)
            .unwrap();
        assert_eq!(payload.detail, "-123");
        let wire = bytes.get(payload.start..payload.end).unwrap();
        assert_eq!(
            wire,
            if msb_first {
                &[0xF1, 0x23]
            } else {
                &[0x23, 0xF1]
            }
        );
    }
}
