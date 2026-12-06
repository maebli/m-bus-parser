from pathlib import Path
import sys

definition = """    pub const fn to_id(&self) -> u16 {
        (self.code[0] as u16 - 64) * 32 * 32
            + (self.code[1] as u16 - 64) * 32
            + (self.code[2] as u16 - 64)
    }"""
path = Path(sys.argv[1])
source = path.read_text()
if source.count(definition) != 1 or "proof_char_to_u16" in source:
    raise ValueError("Unexpected manufacturer encoding source")
projected = definition
for index in range(3):
    definition_cast = f"self.code[{index}] as u16"
    projected = projected.replace(f"({definition_cast} - 64)", f"(proof_char_to_u16(self.code[{index}]) - 64)")
path.write_text(source.replace(definition, projected) + "\nconst fn proof_char_to_u16(value: char) -> u16 { value as u16 }\n")
