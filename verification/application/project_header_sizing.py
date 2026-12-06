from pathlib import Path
import sys

source_root = Path(sys.argv[1])
dif = source_root / "data_information.rs"
dif_source = dif.read_text()
borrowed = "if let Some(dife) = &self.data_information_field_extension {"
assert dif_source.count(borrowed) == 1
dif.write_text(dif_source.replace(
    borrowed, "if let Some(dife) = self.data_information_field_extension.as_ref() {"
))

vif = source_root / "value_information.rs"
vif_source = vif.read_text()
original = """    pub fn get_size(&self) -> usize {
        let mut size = 1;
        if let Some(vife) = &self.value_information_extension {
            size += vife.0.len();
        }
        if let Some(plaintext_vife) = &self.plaintext_vife {
            // 1 byte for the length of the ASCII string
            size += plaintext_vife.ascii_len() + 1;
        }
        size
    }
}
"""
projected = """    pub fn get_size(&self) -> usize {
        let size = 1 + self.proof_extension_size();
        size + self.proof_plaintext_size()
    }

    fn proof_extension_size(&self) -> usize {
        match self.value_information_extension.as_ref() {
            Some(vife) => vife.proof_byte_len(),
            None => 0,
        }
    }

    fn proof_plaintext_size(&self) -> usize {
        match self.plaintext_vife.as_ref() {
            Some(plaintext) => plaintext.ascii_len() + 1,
            None => 0,
        }
    }
}

impl ValueInformationFieldExtensions<'_> {
    fn proof_byte_len(&self) -> usize {
        self.0.len()
    }
}
"""
assert vif_source.count(original) == 1
vif.write_text(vif_source.replace(original, projected))
