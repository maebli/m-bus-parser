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

#[cfg(feature = "oms-gen5")]
#[test]
fn nested_oms_sensor_selector_is_consumed_before_value_and_modifiers() {
    use m_bus_application_layer::value_information::{Unit, UnitName, ValueLabel};

    let data = [0x01, 0xFD, 0xFD, 0xA5, 0x77, 42, 0x01, 0x13, 9];
    let mut records = parse_data_records(&data);
    let record = records.next().unwrap().unwrap();
    let metadata = record.value_information().unwrap();
    assert_eq!(metadata.decimal_scale_exponent, 1);
    assert!(metadata.labels().eq([ValueLabel::Turbidity]));
    assert!(metadata.units().eq([Unit {
        name: UnitName::FormazinNephelometricUnit,
        exponent: 1,
    }]));
    assert_eq!(record.raw_bytes(), &data[..6]);
    assert_eq!(records.next().unwrap().unwrap().raw_bytes(), &data[6..]);
    assert!(records.next().is_none());
}

#[cfg(feature = "oms-gen5")]
#[test]
fn nested_oms_selectors_expose_quantity_and_preserve_record_bytes() {
    use m_bus_application_layer::value_information::{UnitName, ValueLabel::*};

    for (selector, label, scale, units) in [
        (0x01, SubDeviceTypeList, 0, &[][..]),
        (
            0x10,
            CarbonDioxideConcentration,
            0,
            &[(UnitName::PartsPerMillion, 1)][..],
        ),
        (
            0x11,
            CarbonDioxideConcentration,
            1,
            &[(UnitName::PartsPerMillion, 1)][..],
        ),
        (
            0x12,
            CarbonMonoxideConcentration,
            0,
            &[(UnitName::PartsPerMillion, 1)][..],
        ),
        (
            0x13,
            CarbonMonoxideConcentration,
            1,
            &[(UnitName::PartsPerMillion, 1)][..],
        ),
        (
            0x14,
            VolatileOrganicCompoundConcentration,
            0,
            &[(UnitName::PartsPerBillion, 1)][..],
        ),
        (
            0x15,
            VolatileOrganicCompoundConcentration,
            1,
            &[(UnitName::PartsPerBillion, 1)][..],
        ),
        (
            0x16,
            VolatileOrganicCompoundConcentration,
            0,
            &[(UnitName::Microgram, 1), (UnitName::Meter, -3)][..],
        ),
        (
            0x17,
            ParticleMassConcentration,
            0,
            &[(UnitName::Microgram, 1), (UnitName::Meter, -3)][..],
        ),
        (
            0x18,
            Pm1MassConcentration,
            0,
            &[(UnitName::Microgram, 1), (UnitName::Meter, -3)][..],
        ),
        (
            0x19,
            Pm2_5MassConcentration,
            0,
            &[(UnitName::Microgram, 1), (UnitName::Meter, -3)][..],
        ),
        (
            0x1A,
            Pm10MassConcentration,
            0,
            &[(UnitName::Microgram, 1), (UnitName::Meter, -3)][..],
        ),
        (
            0x1B,
            ParticleCountConcentration,
            5,
            &[(UnitName::Meter, -3)][..],
        ),
        (0x1C, Pm1CountConcentration, 5, &[(UnitName::Meter, -3)][..]),
        (
            0x1D,
            Pm2_5CountConcentration,
            5,
            &[(UnitName::Meter, -3)][..],
        ),
        (
            0x1E,
            Pm10CountConcentration,
            5,
            &[(UnitName::Meter, -3)][..],
        ),
        (0x1F, Illuminance, 0, &[(UnitName::Lux, 1)][..]),
        (0x20, LuminousIntensity, 0, &[(UnitName::Candela, 1)][..]),
        (
            0x21,
            Irradiance,
            0,
            &[(UnitName::Watt, 1), (UnitName::Meter, -2)][..],
        ),
        (
            0x22,
            WindSpeed,
            0,
            &[(UnitName::Meter, 1), (UnitName::Second, -1)][..],
        ),
        (
            0x23,
            Rainfall,
            0,
            &[(UnitName::Liter, 1), (UnitName::Millimeter, -2)][..],
        ),
        (0x24, SoundLevel, 0, &[(UnitName::DecibelAWeighted, 1)][..]),
        (
            0x25,
            Turbidity,
            0,
            &[(UnitName::FormazinNephelometricUnit, 1)][..],
        ),
        (0x26, Reserved, 0, &[][..]),
        (0x27, Acidity, -1, &[(UnitName::PH, 1)][..]),
        (0x2C, RemovalCount, 0, &[][..]),
        (0x2D, TestButtonOperationCount, 0, &[][..]),
        (0x2E, AlarmCount, 0, &[][..]),
        (0x2F, AlarmMuteOperationCount, 0, &[][..]),
        (0x30, ObstacleDetectionCount, 0, &[][..]),
        (0x31, SmokeEntryBlockageCount, 0, &[][..]),
        (0x32, SmokeChamberDefectCount, 0, &[][..]),
        (0x33, FailedSelfTestCount, 0, &[][..]),
        (0x34, SounderDefectCount, 0, &[][..]),
        (0x38, BatteryLevel, 0, &[(UnitName::Percent, 1)][..]),
        (
            0x39,
            SmokeChamberPollution,
            0,
            &[(UnitName::Percent, 1)][..],
        ),
        (0x3A, Distance, 0, &[(UnitName::Millimeter, 1)][..]),
        (0x3B, Distance, 0, &[(UnitName::Centimeter, 1)][..]),
        (0x3E, MoistureLevel, 0, &[(UnitName::Percent, 1)][..]),
        (0x40, PressureStatus, 0, &[][..]),
        (0x41, SmokeAlarmStatus, 0, &[][..]),
        (0x42, CarbonMonoxideAlarmStatus, 0, &[][..]),
        (0x43, HeatAlarmStatus, 0, &[][..]),
        (0x44, DoorWindowLockStatus, 0, &[][..]),
    ] {
        let data = [0x01, 0xFD, 0xFD, selector, 42];
        let record = parse_data_records(&data).next().unwrap().unwrap();
        let metadata = record.value_information().unwrap();
        assert!(metadata.labels().eq([label]), "{selector:02X}");
        assert!(
            metadata
                .units()
                .map(|unit| (unit.name, unit.exponent))
                .eq(units.iter().copied()),
            "{selector:02X}"
        );
        assert_eq!(metadata.decimal_scale_exponent, scale, "{selector:02X}");
        assert_eq!(metadata.decimal_offset_exponent, 0, "{selector:02X}");
        assert_eq!(record.raw_bytes(), &data);
    }
}

#[cfg(not(feature = "oms-gen5"))]
#[test]
fn legacy_profile_preserves_raw_oms_selector_without_inventing_modifiers() {
    use m_bus_application_layer::value_information::ValueLabel;

    let data = [0x01, 0xFD, 0xFD, 0xA5, 0x77, 42];
    let record = parse_data_records(&data).next().unwrap().unwrap();
    let metadata = record.value_information().unwrap();
    assert!(metadata.labels().eq([ValueLabel::Reserved]));
    assert!(metadata.units().next().is_none());
    assert_eq!(metadata.decimal_scale_exponent, 1);
    assert_eq!(record.raw_bytes(), &data);
}

#[test]
fn remaining_battery_lifetime_preserves_day_month_and_year_units() {
    use m_bus_application_layer::value_information::{Unit, UnitName, ValueLabel};

    for (data, name) in [
        (&[0x01, 0xFD, 0x74, 42][..], UnitName::Day),
        (&[0x01, 0xFD, 0xFD, 0x02, 42][..], UnitName::Month),
        (&[0x01, 0xFD, 0xFD, 0x03, 42][..], UnitName::Year),
    ] {
        let record = parse_data_records(data).next().unwrap().unwrap();
        let metadata = record.value_information().unwrap();
        assert!(metadata.labels().eq([ValueLabel::RemainingBatteryLifeTime]));
        assert!(metadata.units().eq([Unit { name, exponent: 1 }]));
        assert_eq!(metadata.decimal_scale_exponent, 0);
        assert_eq!(record.raw_bytes(), data);
    }
}

#[test]
fn adjacent_main_vif_codes_keep_their_own_labels() {
    use m_bus_application_layer::value_information::ValueLabel;

    for (data, label) in [
        (
            &[0x01, 0xFD, 0x73, 42][..],
            ValueLabel::ListeningWindowManagementData,
        ),
        (
            &[0x01, 0xFD, 0x76, 42][..],
            ValueLabel::DataContainerForManufacturerSpecificProtocol,
        ),
        (
            &[0x01, 0xFD, 0xFD, 0x00, 42][..],
            ValueLabel::CurrentlySelectedApplication,
        ),
    ] {
        let record = parse_data_records(data).next().unwrap().unwrap();
        assert!(record.value_information().unwrap().labels().eq([label]));
    }
}

#[test]
fn main_extension_decodes_nominal_transmission_periods_and_battery_years() {
    use m_bus_application_layer::value_information::{Unit, UnitName, ValueLabel};

    for (selector, label, unit) in [
        (
            0x3C,
            ValueLabel::PeriodOfNormalDataTransmission,
            UnitName::Second,
        ),
        (
            0x3D,
            ValueLabel::PeriodOfNormalDataTransmission,
            UnitName::Minute,
        ),
        (
            0x3E,
            ValueLabel::PeriodOfNormalDataTransmission,
            UnitName::Hour,
        ),
        (
            0x3F,
            ValueLabel::PeriodOfNormalDataTransmission,
            UnitName::Day,
        ),
        (0x6F, ValueLabel::OperatingTimeBattery, UnitName::Year),
    ] {
        let wire = [0x01, 0xFD, selector, 42, 0x01, 0x13, 9];
        let mut records = parse_data_records(&wire);
        let record = records.next().unwrap().unwrap();
        let metadata = record.value_information().unwrap();
        assert!(metadata.labels().eq([label]), "FD {selector:02X}");
        assert!(
            metadata.units().eq([Unit {
                name: unit,
                exponent: 1
            }]),
            "FD {selector:02X}"
        );
        assert_eq!(metadata.decimal_scale_exponent, 0);
        assert_eq!(record.raw_bytes(), &wire[..4]);
        assert_eq!(records.next().unwrap().unwrap().raw_bytes(), &wire[4..]);
        assert!(records.next().is_none());
    }
}

#[test]
fn main_extension_wireless_container_keeps_its_payload_and_following_record() {
    use m_bus_application_layer::value_information::ValueLabel;

    let wire = [0x0D, 0xFD, 0x3B, 2, 0x12, 0x34, 0x01, 0x13, 9];
    let mut records = parse_data_records(&wire);
    let record = records.next().unwrap().unwrap();
    assert!(record
        .value_information()
        .unwrap()
        .labels()
        .eq([ValueLabel::DataContainerForWmbusProtocol]));
    assert_eq!(record.raw_bytes(), &wire[..6]);
    assert_eq!(records.next().unwrap().unwrap().raw_bytes(), &wire[6..]);
    assert!(records.next().is_none());
}

#[test]
fn main_extension_distinguishes_tariff_timing_from_day_change() {
    use m_bus_application_layer::{
        data_information::DataType,
        value_information::{UnitName, ValueLabel},
    };

    for (selector, label, unit) in [
        (0x30, ValueLabel::StartOfTariff, None),
        (0x31, ValueLabel::DurationOfTariff, Some(UnitName::Minute)),
        (0x32, ValueLabel::DurationOfTariff, Some(UnitName::Hour)),
        (0x33, ValueLabel::DurationOfTariff, Some(UnitName::Day)),
        (0x34, ValueLabel::PeriodOfTariff, Some(UnitName::Second)),
        (0x35, ValueLabel::PeriodOfTariff, Some(UnitName::Minute)),
        (0x36, ValueLabel::PeriodOfTariff, Some(UnitName::Hour)),
        (0x37, ValueLabel::PeriodOfTariff, Some(UnitName::Day)),
        (0x38, ValueLabel::PeriodOfTariff, Some(UnitName::Month)),
        (0x39, ValueLabel::PeriodOfTariff, Some(UnitName::Year)),
        (0x65, ValueLabel::TimePointOfDayChange, None),
    ] {
        let wire = [0x01, 0xFD, selector | 0x80, 0x77, 42, 0x01, 0x13, 9];
        let mut records = parse_data_records(&wire);
        let record = records.next().unwrap().unwrap();
        let metadata = record.value_information().unwrap();
        assert!(metadata.labels().eq([label]), "FD {selector:02X}");
        assert!(
            metadata
                .units()
                .map(|u| (u.name, u.exponent))
                .eq(unit.map(|name| (name, 1))),
            "FD {selector:02X}"
        );
        assert_eq!(metadata.decimal_scale_exponent, 1);
        assert_eq!(record.raw_bytes(), &wire[..5]);
        assert_eq!(record.data.value, Some(DataType::Number(42.0)));
        assert_eq!(records.next().unwrap().unwrap().raw_bytes(), &wire[5..]);
        assert!(records.next().is_none());
    }
}

#[test]
fn main_vife_unsigned_binary_and_bcd_preserve_the_following_record() {
    use m_bus_application_layer::data_information::DataType;

    let wire = [
        0x01, 0xFD, 0x3C, 0xFE, 0x09, 0xFD, 0x35, 0xF9, 0x01, 0x13, 0xFF,
    ];
    let mut records = parse_data_records(&wire);
    assert_eq!(
        records.next().unwrap().unwrap().value(),
        Some(&DataType::Number(254.0))
    );
    assert_eq!(
        records.next().unwrap().unwrap().value(),
        Some(&DataType::Number(-9.0))
    );
    assert_eq!(
        records.next().unwrap().unwrap().value(),
        Some(&DataType::Number(-1.0))
    );
    assert_eq!(records.consumed_bytes(), wire.len());
}

#[test]
fn main_vife_type_c_decodes_fixed_widths_in_both_orders_and_recovers_invalid_values() {
    use m_bus_application_layer::data_information::{DataInformationError, DataType};
    use m_bus_application_layer::variable_user_data::DataRecordError;

    for (dif, width) in [
        (0x01, 1),
        (0x02, 2),
        (0x03, 3),
        (0x04, 4),
        (0x06, 6),
        (0x07, 8),
    ] {
        let max_valid = (u64::MAX >> (64 - width * 8)) - 1;
        for msb_first in [false, true] {
            let mut frame = if msb_first {
                vec![0x76, 0x12, 0x34, 0x56, 0x78, 0x40, 0x24]
            } else {
                vec![0x72, 0x78, 0x56, 0x34, 0x12, 0x24, 0x40]
            };
            frame.extend([1, 7, 0x10, 0, 0, 0]);
            frame.extend([dif, 0xFD, 0xBC, 0x76]);
            if msb_first {
                frame.extend(&max_valid.to_be_bytes()[8 - width..]);
            } else {
                frame.extend(&max_valid.to_le_bytes()[..width]);
            }
            frame.extend([dif, 0xFD, 0x3C]);
            frame.extend([0xFF; 8].iter().take(width));
            frame.extend([0x01, 0x13, 0xFF]);

            let block = parse_application_layer(&frame).unwrap();
            let mut records = block.data_records().unwrap();
            let unsigned = records.next().unwrap().unwrap();
            assert_eq!(unsigned.unsigned_integer_value(msb_first), Some(max_valid));
            assert_eq!(unsigned.value(), Some(&DataType::Number(max_valid as f64)));
            assert_eq!(unsigned.raw_bytes().len(), width + 4);
            assert_eq!(
                records.next().unwrap().unwrap_err(),
                DataRecordError::DataInformationError(
                    DataInformationError::InvalidValueInformation
                )
            );
            let control = records.next().unwrap().unwrap();
            assert_eq!(control.value(), Some(&DataType::Number(-1.0)));
            assert_eq!(control.unsigned_integer_value(msb_first), None);
            assert!(records.next().is_none());
        }

        let truncated_wire = [dif, 0xFD, 0x3C];
        let truncated = parse_data_records(&truncated_wire).next().unwrap();
        assert_eq!(truncated.unwrap_err(), DataRecordError::InsufficientData);
    }
}

#[test]
fn only_the_listed_main_selectors_choose_type_c() {
    use m_bus_application_layer::data_information::DataType;

    let expected_unsigned = [
        0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16,
        0x18, 0x19, 0x1C, 0x1D, 0x20, 0x21, 0x22, 0x23, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x31, 0x32,
        0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3C, 0x3D, 0x3E, 0x3F, 0x63, 0x64, 0x66, 0x67,
        0x68, 0x69, 0x6A, 0x6B, 0x74, 0x75,
    ];
    for code in 0..=0x7F {
        let wire = [0x01, 0xFD, code, 0xFE];
        let record = parse_data_records(&wire).next().unwrap().unwrap();
        let unsigned = expected_unsigned.contains(&code);
        assert_eq!(
            record.unsigned_integer_value(false),
            unsigned.then_some(254)
        );
        let number = if unsigned { 254.0 } else { -2.0 };
        assert_eq!(
            record.value(),
            Some(&DataType::Number(number)),
            "{code:02X}"
        );
    }
    for wire in [
        [0x01, 0xFD, 0xFD, 0x3C, 0xFE],
        [0x01, 0xFD, 0xBA, 0x3C, 0xFE],
    ] {
        let record = parse_data_records(&wire).next().unwrap().unwrap();
        assert_eq!(record.unsigned_integer_value(false), None);
        assert_eq!(record.value(), Some(&DataType::Number(-2.0)));
    }
}

#[test]
fn nested_remaining_battery_lifetime_uses_type_c_and_keeps_other_payloads() {
    use m_bus_application_layer::data_information::{DataInformationError, DataType};
    use m_bus_application_layer::variable_user_data::DataRecordError;

    let wire = [
        0x01, 0xFD, 0xFD, 0x02, 0xFE, 0x01, 0xFD, 0xFD, 0x83, 0x76, 0xFF, 0x09, 0xFD, 0xFD, 0x03,
        0xF9, 0x01, 0xFD, 0xFD, 0x3E, 0xFE,
    ];
    let mut records = parse_data_records(&wire);
    let months = records.next().unwrap().unwrap();
    assert_eq!(months.unsigned_integer_value(false), Some(254));
    assert_eq!(months.value(), Some(&DataType::Number(254.0)));
    assert_eq!(
        records.next().unwrap().unwrap_err(),
        DataRecordError::DataInformationError(DataInformationError::InvalidValueInformation)
    );
    let bcd_years = records.next().unwrap().unwrap();
    assert_eq!(bcd_years.value(), Some(&DataType::Number(-9.0)));
    let moisture = records.next().unwrap().unwrap();
    assert_eq!(moisture.unsigned_integer_value(false), None);
    assert_eq!(moisture.value(), Some(&DataType::Number(-2.0)));
    assert_eq!(records.consumed_bytes(), wire.len());
}

#[test]
fn orthogonal_per_litre_preserves_negative_dimension() {
    use m_bus_application_layer::value_information::{Unit, UnitName};

    let wire = [0x01, 0x93, 0xAC, 0x2C, 42];
    let record = parse_data_records(&wire).next().unwrap().unwrap();
    let metadata = record.value_information().unwrap();
    let per_litre = Unit {
        name: UnitName::Liter,
        exponent: -1,
    };
    assert!(metadata.units().eq([
        Unit {
            name: UnitName::Meter,
            exponent: 3,
        },
        per_litre,
        per_litre,
    ]));
}

#[test]
fn orthogonal_date_selectors_preserve_period_boundaries() {
    use m_bus_application_layer::value_information::ValueLabel;

    let wire = [0x04, 0xED, 0xEA, 0xEB, 0xEE, 0xEF, 0x6A, 0, 0, 0, 0];
    let record = parse_data_records(&wire).next().unwrap().unwrap();
    let metadata = record.value_information().unwrap();
    assert!(metadata.labels().eq([
        ValueLabel::DateTime,
        ValueLabel::DateOfBeginFirst,
        ValueLabel::DateOfEndFirst,
        ValueLabel::DateOfBeginLast,
        ValueLabel::DateOfEndLast,
        ValueLabel::DateOfBeginFirst,
    ]));
}
