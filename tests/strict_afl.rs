#![allow(clippy::unwrap_used)]

use m_bus_core::{authentication::AuthenticationHeader, ApplicationLayerError};
use m_bus_parser::user_data::{parse_application_layer, parse_application_layer_strict_afl};

const WITHOUT_LENGTH: &str =
    "900f002c25b30a0000596d330a224ce0287a7500100710d371c801d409b0d928d5659759c2ec9302fd170000";
const WITH_LENGTH: &str =
    "9011003c65b30a0000b9e605751565293816007a7500100710d371c801d409b0d928d5659759c2ec93";
const LENGTH_ERROR: ApplicationLayerError = ApplicationLayerError::InvalidPayload {
    field: "AFL message length",
};

#[test]
fn strict_afl_rejects_message_length_on_an_unfragmented_message() {
    let bytes = hex::decode(WITH_LENGTH).unwrap();
    assert_eq!(
        AuthenticationHeader::parse(&bytes).unwrap().message_length,
        Some(22)
    );
    assert_eq!(
        AuthenticationHeader::parse_strict(&bytes),
        Err(LENGTH_ERROR)
    );
    assert!(parse_application_layer(&bytes).is_ok());
    assert_eq!(
        parse_application_layer_strict_afl(&bytes),
        Err(LENGTH_ERROR)
    );
}

#[test]
fn strict_afl_forwards_the_length_error_through_ell_i_and_iii() {
    let bytes = hex::decode(WITH_LENGTH).unwrap();
    for prefix in [
        &[0x8C, 0x20, 0x75][..],
        &[0x8E, 0x20, 0x75, 0, 0, 0, 0, 0, 0, 0, 0],
    ] {
        let mut packet = prefix.to_vec();
        packet.extend_from_slice(&bytes);
        assert!(parse_application_layer(&packet).is_ok());
        assert_eq!(
            parse_application_layer_strict_afl(&packet),
            Err(LENGTH_ERROR)
        );
    }
}

#[test]
fn malformed_nested_afl_preserves_the_compatible_error_mapping() {
    let mut bytes = hex::decode(WITH_LENGTH).unwrap();
    *bytes.get_mut(17).unwrap() = 0;
    assert_eq!(AuthenticationHeader::parse(&bytes), Err(LENGTH_ERROR));
    let mut packet = vec![0x8C, 0x20, 0x75];
    packet.extend(bytes);
    assert_eq!(
        parse_application_layer(&packet),
        Err(ApplicationLayerError::MissingControlInformation)
    );
    assert_eq!(
        parse_application_layer_strict_afl(&packet),
        Err(LENGTH_ERROR)
    );
}

#[test]
fn strict_afl_accepts_the_header_without_the_optional_length() {
    let bytes = hex::decode(WITHOUT_LENGTH).unwrap();
    assert_eq!(
        AuthenticationHeader::parse_strict(&bytes),
        AuthenticationHeader::parse(&bytes)
    );
    assert_eq!(
        parse_application_layer_strict_afl(&bytes),
        parse_application_layer(&bytes)
    );
}

fn wired_frame(application: &[u8]) -> Vec<u8> {
    let length = u8::try_from(application.len() + 2).unwrap();
    let mut frame = vec![0x68, length, length, 0x68, 0x08, 0x03];
    frame.extend_from_slice(application);
    let checksum = frame.iter().skip(4).copied().fold(0u8, u8::wrapping_add);
    frame.extend([checksum, 0x16]);
    frame
}

fn wireless_frame(application: &[u8]) -> Vec<u8> {
    let length = u8::try_from(application.len() + 9).unwrap();
    let mut frame = vec![length, 0x44, 0x93, 0x15, 0x78, 0x56, 0x34, 0x12, 0x33, 0x03];
    frame.extend_from_slice(application);
    frame
}

#[cfg(all(feature = "std", feature = "oms-gen5"))]
#[test]
fn oms_validator_reports_unfragmented_afl_message_length_on_both_links() {
    use m_bus_parser::{decode_bytes, DecodeOptions};

    for (application, expected) in [(WITH_LENGTH, "failed"), (WITHOUT_LENGTH, "passed")] {
        let application = hex::decode(application).unwrap();
        for frame in [wired_frame(&application), wireless_frame(&application)] {
            let decoded = decode_bytes(&frame, &DecodeOptions::default()).unwrap();
            let validation = decoded.assess_oms_5_0_1();
            let finding = validation
                .findings
                .iter()
                .find(|finding| finding.rule == "Unfragmented AFL length field")
                .unwrap();
            assert_eq!(finding.status.as_str(), expected);
        }
    }
}

#[test]
fn strict_afl_frame_apis_report_the_same_nested_length_error() {
    use m_bus_parser::{mbus_data::MbusData, MbusError, WiredFrame, WirelessFrame};

    let bytes = hex::decode(WITH_LENGTH).unwrap();
    for prefix in [
        &[][..],
        &[0x8C, 0x20, 0x75],
        &[0x8E, 0x20, 0x75, 0, 0, 0, 0, 0, 0, 0, 0],
    ] {
        let mut packet = prefix.to_vec();
        packet.extend_from_slice(&bytes);
        let wired = wired_frame(&packet);
        let wireless = wireless_frame(&packet);

        assert!(MbusData::<WiredFrame>::try_from(wired.as_slice())
            .unwrap()
            .user_data
            .is_some());
        assert!(MbusData::<WirelessFrame>::try_from(wireless.as_slice())
            .unwrap()
            .user_data
            .is_some());
        for error in [
            MbusData::<WiredFrame>::parse_strict_afl(&wired).unwrap_err(),
            MbusData::<WirelessFrame>::parse_strict_afl(&wireless).unwrap_err(),
        ] {
            assert_eq!(error, MbusError::ApplicationLayerError(LENGTH_ERROR));
        }
    }
}

#[test]
fn strict_afl_frame_apis_accept_the_unfragmented_message_without_length() {
    use m_bus_parser::{mbus_data::MbusData, WiredFrame, WirelessFrame};

    let application = hex::decode(WITHOUT_LENGTH).unwrap();
    let wired = wired_frame(&application);
    let wireless = wireless_frame(&application);
    assert!(MbusData::<WiredFrame>::parse_strict_afl(&wired)
        .unwrap()
        .user_data
        .is_some());
    assert!(MbusData::<WirelessFrame>::parse_strict_afl(&wireless)
        .unwrap()
        .user_data
        .is_some());
}

#[test]
fn strict_afl_wireless_frame_api_preserves_ell_only_frames() {
    use m_bus_parser::{mbus_data::MbusData, user_data::UserDataBlock, WirelessFrame};

    let mut frame = wireless_frame(&[0x8C, 0x20, 0x01]);
    *frame.get_mut(1).unwrap() = 0x47;
    let parsed = MbusData::<WirelessFrame>::parse_strict_afl(&frame).unwrap();
    assert!(matches!(
        parsed.user_data,
        Some(UserDataBlock::ExtendedLinkLayerOnly(_))
    ));
}

#[test]
fn public_frame_decoders_only_offer_records_for_plaintext() {
    use m_bus_parser::{
        mbus_data::MbusData, user_data::data_information::DataType, user_data::UserDataBlock,
        WiredFrame, WirelessFrame,
    };

    let payload = [
        0x01, 0x13, 0x2a, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f, 0x2f,
        0x2f,
    ];
    for (configuration, encrypted) in [
        ([0x10, 0x05], true),
        ([0x00, 0x05], false),
        ([0x00, 0x00], false),
    ] {
        let [configuration_low, configuration_high] = configuration;
        let long = [
            0x72,
            0x78,
            0x56,
            0x34,
            0x12,
            0x93,
            0x15,
            0x33,
            0x03,
            0x01,
            0x00,
            configuration_low,
            configuration_high,
        ];
        let short = [0x7a, 0x01, 0x00, configuration_low, configuration_high];
        for header in [long.as_slice(), short.as_slice()] {
            let application = [header, &payload].concat();
            let wired = wired_frame(&application);
            let wireless = wireless_frame(&application);
            #[cfg(feature = "std")]
            if header == long {
                let xml = m_bus_parser::serialize_mbus_data(&hex::encode(&wired), "xml", None);
                assert!(xml.contains("<SlaveInformation>"));
                assert_eq!(xml.contains("<DataRecord"), !encrypted);
            }

            for (block, records) in [
                MbusData::<WiredFrame>::try_from(wired.as_slice())
                    .map(|decoded| (decoded.user_data, decoded.data_records)),
                MbusData::<WiredFrame>::parse_strict_afl(&wired)
                    .map(|decoded| (decoded.user_data, decoded.data_records)),
                MbusData::<WirelessFrame>::try_from(wireless.as_slice())
                    .map(|decoded| (decoded.user_data, decoded.data_records)),
                MbusData::<WirelessFrame>::parse_strict_afl(&wireless)
                    .map(|decoded| (decoded.user_data, decoded.data_records)),
                MbusData::<WirelessFrame>::from_crc_free(&wireless)
                    .map(|decoded| (decoded.user_data, decoded.data_records)),
            ]
            .into_iter()
            .map(Result::unwrap)
            {
                let block = block.unwrap();
                assert_eq!(block.is_encrypted(), Some(encrypted));
                match &block {
                    UserDataBlock::VariableDataStructureWithLongTplHeader {
                        variable_data_block,
                        ..
                    }
                    | UserDataBlock::VariableDataStructureWithShortTplHeader {
                        variable_data_block,
                        ..
                    } => {
                        assert_eq!(*variable_data_block, &payload);
                    }
                    _ => unreachable!(),
                }
                assert_eq!(block.data_records().is_some(), !encrypted);
                assert_eq!(records.is_some(), !encrypted);
                if let Some(mut records) = records {
                    assert_eq!(
                        records.next().unwrap().unwrap().value(),
                        Some(&DataType::Number(42.0))
                    );
                    assert!(records.next().is_none());
                }
            }
        }
    }
}

#[test]
fn ell_ii_record_availability_uses_the_session_encryption_bits() {
    use m_bus_parser::{
        mbus_data::MbusData, user_data::data_information::DataType, user_data::UserDataBlock,
        WirelessFrame,
    };

    let payload = [0x01, 0x13, 0x2a];
    for enc in 0..=7 {
        let encrypted = enc != 0;
        let application = [
            &[
                0x8d,
                0x20,
                0x27,
                0xe1,
                0x02,
                0xf3,
                0x04 | (enc << 5),
                0x34,
                0x12,
            ],
            payload.as_slice(),
        ]
        .concat();
        let bytes = wireless_frame(&application);
        let strict = MbusData::<WirelessFrame>::parse_strict_afl(&bytes);
        let strict = if encrypted {
            Some(strict.unwrap())
        } else {
            assert!(matches!(
                strict,
                Err(m_bus_parser::MbusError::ApplicationLayerError(
                    ApplicationLayerError::InvalidControlInformation { byte: 0x01 }
                ))
            ));
            None
        };
        for parsed in [
            MbusData::<WirelessFrame>::try_from(bytes.as_slice()).unwrap(),
            MbusData::<WirelessFrame>::from_crc_free(&bytes).unwrap(),
        ]
        .into_iter()
        .chain(strict)
        {
            let block = parsed.user_data.unwrap();
            assert_eq!(block.is_encrypted(), Some(encrypted));
            assert_eq!(block.data_records().is_some(), !encrypted);
            assert_eq!(parsed.data_records.is_some(), !encrypted);
            let UserDataBlock::VariableDataStructureWithShortTplHeader {
                variable_data_block,
                ..
            } = block
            else {
                unreachable!();
            };
            assert_eq!(variable_data_block, &payload);
            if let Some(mut records) = parsed.data_records {
                assert_eq!(
                    records.next().unwrap().unwrap().value(),
                    Some(&DataType::Number(42.0))
                );
                assert!(records.next().is_none());
            }
        }

        #[cfg(feature = "std")]
        {
            use m_bus_parser::{
                annotate::{annotate_frame, SegmentKind},
                decode_bytes, DecodeOptions,
            };

            let decoded = decode_bytes(&bytes, &DecodeOptions::default()).unwrap();
            assert_eq!(
                decoded.security.payload_protection,
                if encrypted { "encrypted" } else { "cleartext" }
            );
            assert_eq!(decoded.transport.header_kind.as_deref(), Some("ell"));
            assert_eq!(decoded.records.len(), usize::from(!encrypted));
            let xml = m_bus_parser::serialize_mbus_data(&hex::encode(&bytes), "xml", None);
            assert!(xml.contains("<SlaveInformation>"));
            assert!(xml.contains("<AccessNumber>39</AccessNumber>"));
            assert!(!xml.contains("<Status>"));
            assert!(!xml.contains("<Signature>"));
            assert_eq!(xml.contains("<DataRecord"), !encrypted);
            let segments = annotate_frame(&bytes).unwrap();
            assert_eq!(
                segments
                    .iter()
                    .any(|item| item.kind == SegmentKind::EncryptedPayload
                        && item.start == 19
                        && item.end == 22),
                encrypted
            );
            assert_eq!(
                segments.iter().any(|item| item.kind == SegmentKind::Dif),
                !encrypted
            );
        }
    }
}

fn clear_ell_ii(payload: &[u8]) -> Vec<u8> {
    let crc = wireless_mbus_link_layer::crc16_en13757(payload).to_le_bytes();
    [
        [0x8d, 0x20, 0x27, 0xe1, 0x02, 0xf3, 0x04].as_slice(),
        &crc,
        payload,
    ]
    .concat()
}

#[test]
fn plaintext_ell_ii_decodes_a_real_inner_ci_before_records() {
    use m_bus_parser::{
        mbus_data::MbusData, user_data::data_information::DataType, user_data::UserDataBlock,
        WirelessFrame,
    };

    let application = clear_ell_ii(&[0x78, 0x01, 0x13, 0x2a]);
    let bytes = wireless_frame(&application);
    for parsed in [
        MbusData::<WirelessFrame>::try_from(bytes.as_slice()).unwrap(),
        MbusData::<WirelessFrame>::from_crc_free(&bytes).unwrap(),
        MbusData::<WirelessFrame>::parse_strict_afl(&bytes).unwrap(),
    ] {
        let UserDataBlock::VariableDataStructureWithoutTplHeader {
            extended_link_layer: Some(ell),
            variable_data_block,
        } = parsed.user_data.unwrap()
        else {
            unreachable!()
        };
        assert_eq!(ell.access_number, 0x27);
        assert!(!ell.is_encrypted());
        assert_eq!(variable_data_block, [0x01, 0x13, 0x2a]);
        let mut records = parsed.data_records.unwrap();
        assert_eq!(
            records.next().unwrap().unwrap().value(),
            Some(&DataType::Number(42.0))
        );
        assert!(records.next().is_none());
    }

    #[cfg(feature = "std")]
    {
        use m_bus_parser::{
            annotate::{annotate_frame, SegmentKind},
            decode_bytes, DecodeOptions,
        };
        let segments = annotate_frame(&bytes).unwrap();
        assert!(segments
            .iter()
            .any(|item| item.kind == SegmentKind::CiField && item.start == 19));
        assert!(segments
            .iter()
            .any(|item| item.kind == SegmentKind::Dif && item.start == 20));
        let output = decode_bytes(&bytes, &DecodeOptions::default()).unwrap();
        assert_eq!(output.records.len(), 1);
        assert!(
            m_bus_parser::serialize_mbus_data(&hex::encode(&bytes), "xml", None)
                .contains("<DataRecord")
        );
    }

    let short = clear_ell_ii(&[0x7a, 0x91, 0, 0x10, 0x05, 0x01, 0x13, 0x2a]);
    let bytes = wireless_frame(&short);
    let parsed = MbusData::<WirelessFrame>::parse_strict_afl(&bytes).unwrap();
    let block = parsed.user_data.unwrap();
    assert_eq!(block.is_encrypted(), Some(true));
    assert!(parsed.data_records.is_none());
    let UserDataBlock::VariableDataStructureWithShortTplHeader {
        extended_link_layer: Some(ell),
        short_tpl_header,
        variable_data_block,
        ..
    } = block
    else {
        unreachable!()
    };
    assert!(!ell.is_encrypted());
    assert_eq!(ell.access_number, 0x27);
    assert_eq!(short_tpl_header.access_number, 0x91);
    assert_eq!(variable_data_block, [0x01, 0x13, 0x2a]);

    #[cfg(feature = "std")]
    {
        use m_bus_parser::{
            annotate::{annotate_frame, SegmentKind},
            decode_bytes, DecodeOptions,
        };

        let segments = annotate_frame(&bytes).unwrap();
        assert!(segments
            .iter()
            .any(|item| item.kind == SegmentKind::CiField && item.start == 19 && item.end == 20));
        assert!(segments.iter().any(|item| {
            item.kind == SegmentKind::EncryptedPayload && item.start == 24 && item.end == 27
        }));
        assert!(!segments.iter().any(|item| item.kind == SegmentKind::Dif));
        let decoded = decode_bytes(&bytes, &DecodeOptions::default()).unwrap();
        assert_eq!(decoded.transport.header_kind.as_deref(), Some("short_tpl"));
        assert!(decoded
            .transport
            .access_numbers
            .iter()
            .any(|access| { access.source == "tpl.short" && access.value == 0x91 }));
        let xml = m_bus_parser::serialize_mbus_data(&hex::encode(&bytes), "xml", None);
        assert!(xml.contains("<AccessNumber>145</AccessNumber>"));
        assert!(xml.contains("<Status>00</Status>"));
        assert!(xml.contains("<Signature>0510</Signature>"));
        assert!(!xml.contains("<DataRecord"));
    }

    let compact = clear_ell_ii(&[0x79, 0x34, 0x12, 0x78, 0x56, 0x01]);
    for parsed in [
        parse_application_layer(&compact),
        parse_application_layer_strict_afl(&compact),
    ] {
        let UserDataBlock::ApplicationMessage(message) = parsed.unwrap() else {
            unreachable!()
        };
        assert_eq!(message.control_information, 0x79);
        assert_eq!(message.payload, [0x34, 0x12, 0x78, 0x56, 0x01]);
        assert_eq!(message.extended_link_layer.unwrap().access_number, 0x27);
    }
}

#[test]
fn plaintext_ell_ii_keeps_inner_errors_and_limits_wrappers() {
    for (payload, expected) in [
        (&[0x72][..], ApplicationLayerError::InsufficientData),
        (&[0x7a][..], ApplicationLayerError::InsufficientData),
        (
            &[0x8c, 0x20, 0x27, 0x78][..],
            ApplicationLayerError::InvalidControlInformation { byte: 0x8c },
        ),
        (
            &[0x90][..],
            ApplicationLayerError::InvalidPayload {
                field: "AFL header",
            },
        ),
    ] {
        let application = clear_ell_ii(payload);
        assert_eq!(parse_application_layer(&application), Err(expected));
        assert_eq!(
            parse_application_layer_strict_afl(&application),
            Err(expected)
        );
    }
    #[cfg(feature = "std")]
    {
        use m_bus_parser::annotate::{annotate_frame, SegmentKind};

        let malformed = clear_ell_ii(&[0x72]);
        let bytes = wireless_frame(&malformed);
        assert!(annotate_frame(&bytes).unwrap().iter().any(|item| {
            item.kind == SegmentKind::Unknown && item.start == 19 && item.end == 20
        }));
    }

    let empty = clear_ell_ii(&[]);
    assert!(parse_application_layer(&empty).is_ok());
    assert_eq!(
        parse_application_layer_strict_afl(&empty),
        Err(ApplicationLayerError::MissingControlInformation)
    );

    let without_length = hex::decode(WITHOUT_LENGTH).unwrap();
    let application = clear_ell_ii(&without_length);
    assert!(parse_application_layer_strict_afl(&application).is_ok());
    let with_length = clear_ell_ii(&hex::decode(WITH_LENGTH).unwrap());
    assert!(parse_application_layer(&with_length).is_ok());
    assert_eq!(
        parse_application_layer_strict_afl(&with_length),
        Err(LENGTH_ERROR)
    );

    let header_end = usize::from(*without_length.get(1).unwrap()) + 2;
    let nested = [without_length.get(..header_end).unwrap(), &[0x8d]].concat();
    let application = clear_ell_ii(&nested);
    let expected = ApplicationLayerError::InvalidPayload {
        field: "AFL transport header",
    };
    assert_eq!(parse_application_layer(&application), Err(expected));
    assert_eq!(
        parse_application_layer_strict_afl(&application),
        Err(expected)
    );
}
