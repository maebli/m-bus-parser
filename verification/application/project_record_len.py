import sys
from pathlib import Path


mode, source, *rest = sys.argv[1:]
source = Path(source)

if mode in ("source", "source-dife"):
    core = Path(rest[0])
    standard = (core / "iter/traits/exact_size.rs").read_text()
    before = """    fn len(&self) -> usize {
        let (lower, upper) = self.size_hint();"""
    start = standard.index(before)
    end = standard.index("\n    }", start)
    implementation = [line.strip() for line in standard[start:end].splitlines()
                      if not line.lstrip().startswith("//")]
    assert implementation == [
        "fn len(&self) -> usize {", "let (lower, upper) = self.size_hint();",
        "assert_eq!(upper, Some(lower));", "lower",
    ]
    branches = (
        ("data_information", "Data", "size += dife.len();", "dife"),
        ("value_information", "Value", "offset += extensions.len();", "&extensions"),
    )
    if mode == "source-dife":
        branches = branches[:1]
    for module, kind, original, receiver in branches:
        symbol = kind.lower()[0] + "ife"
        typename = kind + "InformationFieldExtensions"
        file = source / (module + ".rs")
        text = file.read_text()
        assert text.count(f"impl ExactSizeIterator for {typename}<'_> {{}}") == 1
        assert text.count(original) == 1
        updated = original.split(" += ")[0] + f" += proof_{symbol}_len({receiver});"
        file.write_text(text.replace(original, updated) + f"""

fn proof_{symbol}_len(extensions: &{typename}<'_>) -> usize {{
    let (lower, upper) = extensions.size_hint();
    match upper {{
        Some(length) if length == lower => lower,
        _ => panic!(),
    }}
}}
""")
elif mode in ("proof", "proof-dife", "vif-proof"):
    if mode != "vif-proof":
        raw = source
        raw_lean = raw.read_text()
        before = """  core.iter.traits.exact_size.ExactSizeIterator.len.default
    DataInformationFieldExtensions.Insts.CoreIterTraitsExact_sizeExactSizeIteratorDataInformationFieldExtension"""
        assert raw_lean.count(before) == 1
        raw.write_text(raw_lean.replace(before, "  proof_dife_len"))
    if mode in ("proof", "vif-proof"):
        vif = source if mode == "vif-proof" else Path(rest[0])
        vif_lean = vif.read_text()
        before = """      core.iter.traits.exact_size.ExactSizeIterator.len.default
        ValueInformationFieldExtensions.Insts.CoreIterTraitsExact_sizeExactSizeIteratorValueInformationFieldExtension
        extensions"""
        assert vif_lean.count(before) == 1
        vif.write_text(vif_lean.replace(before, "      proof_vife_len extensions"))
else:
    raise ValueError(mode)
