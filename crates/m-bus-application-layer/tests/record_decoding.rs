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
