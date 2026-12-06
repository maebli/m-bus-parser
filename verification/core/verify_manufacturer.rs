use m_bus_core::{ApplicationLayerError, ManufacturerCode};

const fn check_range(start: u32) {
    let mut raw = start;
    while raw < start + 4096 {
        let word = raw as u16;
        let fields = [(word >> 10) & 31, (word >> 5) & 31, word & 31];
        let valid = fields[0] >= 1
            && fields[0] <= 26
            && fields[1] >= 1
            && fields[1] <= 26
            && fields[2] >= 1
            && fields[2] <= 26;
        match ManufacturerCode::from_id(word) {
            Ok(manufacturer) => {
                assert!(valid);
                let mut index = 0;
                while index < 3 {
                    assert!(manufacturer.code[index] as u32 == 64 + fields[index] as u32);
                    index += 1;
                }
            }
            Err(ApplicationLayerError::InvalidManufacturerCode { code }) => {
                assert!(!valid && code == word);
            }
            Err(_) => panic!("unexpected manufacturer error"),
        }
        raw += 1;
    }
}

macro_rules! check_pages {
    ($($page:literal),+) => {
        $(const _: () = check_range($page * 4096);)+
    };
}

check_pages!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
