use m_bus_application_layer::{parse_application_layer, parse_data_records};

#[test]
fn reserved_data_information_byte_is_skipped_before_the_next_record() {
    let data = [0x3F, 0x01, 0x13, 0x2A];
    let mut records = parse_data_records(&data);
    assert_eq!(records.next().unwrap().unwrap().raw_bytes(), &data[1..]);
    assert!(records.next().is_none());
}

#[test]
fn ell_ii_payload_starts_after_the_session_number_and_crc() {
    let telegram = [0x8D, 0x00, 0x27, 1, 2, 3, 4, 0x34, 0x12, 0x01, 0x13, 0x2A];
    let block = parse_application_layer(&telegram).unwrap();
    let (header, payload) = block.transport_payload().unwrap();
    assert_eq!(header.access_number, 0x27);
    assert_eq!(payload, &[0x01, 0x13, 0x2A]);
}

#[test]
fn short_transport_aliases_preserve_the_header_and_payload() {
    for ci in 0xA0..=0xAF {
        let mut telegram = vec![ci];
        if ci == 0xA0 {
            telegram.push(0x00);
        }
        telegram.extend_from_slice(&[0x27, 0, 0, 0, 0x01, 0x13, 0x2A]);
        let block = parse_application_layer(&telegram).unwrap();
        let (header, payload) = block.transport_payload().unwrap();
        assert_eq!(header.control_information, ci);
        assert_eq!(header.access_number, 0x27);
        assert_eq!(payload, &[0x01, 0x13, 0x2A]);
    }
}

#[test]
fn fixed_response_counter_order_and_signed_status_work_in_both_modes() {
    use m_bus_application_layer::UserDataBlock;

    for msb_first in [false, true] {
        for (status, first, second, expected) in [
            (0, [0x01, 0, 0, 0], [0x35, 0x01, 0, 0], (1, 135)),
            (1, 16i32.to_le_bytes(), (-258i32).to_le_bytes(), (16, -258)),
        ] {
            let mut id = [0x78, 0x56, 0x34, 0x12];
            let mut first = first;
            let mut second = second;
            if msb_first {
                id.reverse();
                first.reverse();
                second.reverse();
            }
            let mut telegram = vec![if msb_first { 0x77 } else { 0x73 }];
            telegram.extend(id);
            telegram.extend([0x0A, status, 0xE9, 0x7E]);
            telegram.extend(first);
            telegram.extend(second);
            let block = parse_application_layer(&telegram).unwrap();
            let UserDataBlock::FixedDataStructure {
                identification_number,
                device_type_and_unit,
                counter1,
                counter2,
                ..
            } = block
            else {
                panic!("expected a fixed response");
            };
            assert_eq!(u32::from(identification_number), 12345678);
            assert_eq!(device_type_and_unit.to_be_bytes(), [0xE9, 0x7E]);
            assert_eq!((counter1.value(), counter2.value()), expected);
        }
    }
}

#[test]
fn variable_binary_integers_preserve_sign_and_magnitude_beyond_eight_bytes() {
    use m_bus_application_layer::{
        data_information::{DataFieldCoding, DataType},
        UserDataBlock,
    };

    let mode2 = [
        0x76, 0x12, 0x34, 0x56, 0x78, 0x40, 0x24, 0x01, 0x07, 0x10, 0x00, 0x00, 0x00,
    ];
    let UserDataBlock::VariableDataStructureWithLongTplHeader {
        long_tpl_header, ..
    } = parse_application_layer(&mode2).unwrap()
    else {
        panic!("expected a long transport header");
    };

    for (lvar, width, exponent) in [(0xE9, 9, 63), (0xE9, 9, 64), (0xF6, 64, 510)] {
        for negative in [false, true] {
            let mut bytes = vec![if negative { 0xFF } else { 0 }; width];
            let (lower, significant) = bytes.split_at_mut(exponent / 8);
            lower.fill(0);
            let bit = 1u8 << (exponent % 8);
            *significant.first_mut().unwrap() = if negative { bit.wrapping_neg() } else { bit };
            let expected = if negative { -1.0 } else { 1.0 } * 2.0f64.powi(exponent as i32);

            for header in [None, Some(&long_tpl_header)] {
                let mut input = vec![lvar];
                if header.is_some() {
                    input.extend(bytes.iter().rev());
                } else {
                    input.extend_from_slice(&bytes);
                }
                input.push(0x7E);
                let data = DataFieldCoding::VariableLength
                    .parse(&input, header)
                    .unwrap();
                assert_eq!(data.value, Some(DataType::LossyNumber(expected)));
                assert_eq!(data.size, width + 1);
            }
        }
    }
}

#[test]
fn type_j_time_consumes_three_bytes_and_preserves_the_following_record() {
    use m_bus_application_layer::data_information::{DataType, SingleEveryOrInvalid::Single};

    let wire = [0x03, 0x6D, 31, 29, 17, 0x01, 0x13, 42];
    let mut records = parse_data_records(&wire);
    let time = records.next().unwrap().unwrap();
    assert_eq!(
        time.value(),
        Some(&DataType::Time(Single(31), Single(29), Single(17)))
    );
    assert_eq!(time.raw_bytes(), &wire[..5]);
    let next = records.next().unwrap().unwrap();
    assert_eq!(next.value(), Some(&DataType::Number(42.0)));
    assert!(records.next().is_none());
}

#[test]
fn public_record_parser_accepts_ten_difes_and_rejects_eleven() {
    use m_bus_application_layer::{
        data_information::{DataInformationError, DataType},
        data_record::DataRecord,
        variable_user_data::DataRecordError,
    };

    let mut ten = vec![0x81];
    ten.extend([0x80; 9]);
    ten.extend([0x11, 0x13, 0x2A]);
    let record = DataRecord::try_from(ten.as_slice()).unwrap();
    assert_eq!(record.raw_bytes(), ten.as_slice());
    assert_eq!(record.data_record_header.get_size(), 12);
    let info = record.data_information().unwrap();
    assert_eq!(info.storage_number, 1 << 37);
    assert_eq!(info.tariff, 1 << 18);
    assert_eq!(record.value(), Some(&DataType::Number(42.0)));

    let mut truncated = vec![0x81];
    truncated.extend([0x80; 9]);
    assert_eq!(
        DataRecord::try_from(truncated.as_slice()),
        Err(DataRecordError::DataInformationError(
            DataInformationError::DataTooShort
        ))
    );

    let mut eleven = vec![0x81];
    eleven.extend([0x80; 10]);
    eleven.extend([0x11, 0x13, 0x2A]);
    assert_eq!(
        DataRecord::try_from(eleven.as_slice()),
        Err(DataRecordError::DataInformationError(
            DataInformationError::DataTooLong
        ))
    );
}
