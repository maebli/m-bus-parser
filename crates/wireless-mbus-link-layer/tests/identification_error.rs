use wireless_mbus_link_layer::{
    DetailedFrameError, FormatAFrame, FrameError, ManufacturerId, WirelessFrame, crc16_en13757,
};

const FRAME: [u8; 11] = [
    0x0A, 0x44, 0x93, 0x15, 0x78, 0x56, 0x34, 0x12, 0x33, 0x03, 0x78,
];

#[test]
fn malformed_packed_identification_reports_its_wire_bytes() {
    let mut frame = FRAME;
    frame[4] = 0x7a;
    let error = DetailedFrameError::InvalidIdentificationNumber {
        bytes: [0x7a, 0x56, 0x34, 0x12],
    };
    assert_eq!(WirelessFrame::parse_detailed(&frame), Err(error));
    assert_eq!(WirelessFrame::from_crc_free_detailed(&frame), Err(error));
    assert_eq!(
        WirelessFrame::try_from(frame.as_slice()),
        Err(FrameError::TooShort)
    );
    assert_eq!(
        WirelessFrame::from_crc_free(&frame),
        Err(FrameError::TooShort)
    );
    assert_eq!(ManufacturerId::parse_detailed(&frame[2..]), Err(error));

    frame[0] = 0x0B;
    assert_eq!(WirelessFrame::parse_detailed(&frame), Err(error));
}

#[test]
fn detailed_decode_preserves_existing_failure_priority() {
    let mut frame = FRAME;
    frame[4] = 0x7a;
    assert_eq!(
        WirelessFrame::parse_detailed(&frame[..7]),
        Err(FrameError::TooShort.into())
    );
    frame[2..4].copy_from_slice(&[0, 0]);
    assert_eq!(
        WirelessFrame::parse_detailed(&frame),
        Err(FrameError::InvalidManufacturerCode { code: 0 }.into())
    );
    let mut frame = FRAME;
    frame[0] = 0x0B;
    assert_eq!(
        WirelessFrame::parse_detailed(&frame),
        Err(FrameError::WrongLength {
            expected: 12,
            actual: 11
        }
        .into())
    );
}

#[test]
fn normalized_format_a_keeps_the_raw_identification_diagnostic() {
    let mut frame = FRAME;
    frame[4] = 0x7a;
    let (header, payload) = frame.split_at(10);
    let wire = [
        header,
        &crc16_en13757(header).to_be_bytes(),
        payload,
        &crc16_en13757(payload).to_be_bytes(),
    ]
    .concat();
    let Some(strict) = FormatAFrame::new_strict(&wire) else {
        panic!("test fixture should have valid Format A framing");
    };
    let normalized: Vec<_> = strict.bytes().collect();
    assert_eq!(
        WirelessFrame::from_crc_free_detailed(&normalized),
        Err(DetailedFrameError::InvalidIdentificationNumber {
            bytes: [0x7a, 0x56, 0x34, 0x12],
        })
    );
    assert_eq!(
        WirelessFrame::from_crc_free(&normalized),
        Err(FrameError::TooShort)
    );
}

#[test]
fn valid_identification_preserves_the_decoded_frame() {
    assert_eq!(
        WirelessFrame::parse_detailed(&FRAME),
        WirelessFrame::try_from(FRAME.as_slice()).map_err(DetailedFrameError::from)
    );
    assert_eq!(
        WirelessFrame::from_crc_free_detailed(&FRAME),
        WirelessFrame::from_crc_free(&FRAME).map_err(DetailedFrameError::from)
    );
    assert_eq!(
        ManufacturerId::parse_detailed(&FRAME[2..]),
        ManufacturerId::try_from(&FRAME[2..]).map_err(DetailedFrameError::from)
    );
}
