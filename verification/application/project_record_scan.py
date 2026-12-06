import sys
from hashlib import sha256
from pathlib import Path


mode, source, *rest = sys.argv[1:]
source = Path(source)

if mode == "source":
    core = Path(rest[0])
    pinned = {
        "iter/traits/iterator.rs": "3133c1c06e4c36ee1267098b84aecc80563743f334f733a71b90d05f69a7121f",
        "iter/adapters/take.rs": "7e6264b3b6d66634b143fe437966579b8c8f6312743c3de83cfa8d802df98b88",
        "iter/adapters/take_while.rs": "fd13b56bf4bba5bf07c9e5ddf10f776c7ca359d449e4cadc37d47b067f682e28",
        "iter/mod.rs": "5996190a6ff0afbd7f5269f1bd3292b3c7222a29c273a5c32acd2fdff10972e6",
        "slice/mod.rs": "825dab9166787f87e3895a214179d1978188746f81e397d75bff49ab0700f480",
        "slice/iter.rs": "6cb6156e617daf67ec15c5510ac58ee85b12cd0edbe4bceb9a4ad9d10f1e4021",
        "slice/iter/macros.rs": "8db181ab6087b436dcc4c350efc7283ecc4912e34ca20d8bf7460fca5084c26c",
        "ops/control_flow.rs": "503a4cbd71a8825e62538a976dc8d81ad1c86c8d5203b42be3749dd6d29c9be2",
        "ops/try_trait.rs": "9c96f4304652ca69728324da45ee790548c5d4e8da953950b128e11b735cb79e",
    }
    for name, fingerprint in pinned.items():
        assert sha256((core / name).read_bytes()).hexdigest() == fingerprint, name
    dife_file = source / "data_information.rs"
    dife = dife_file.read_text()
    before = "        let length = data.iter().take_while(|&&u8| u8 & 0x80 != 0).count();"
    assert dife.count(before) == 1
    dife_file.write_text(dife.replace(before, "        let length = proof_dife_count(data);") + """

fn proof_dife_count(bytes: &[u8]) -> usize {
    let Some((byte, tail)) = crate::proof_split_first(bytes) else {
        return 0;
    };
    if *byte & 0x80 == 0 {
        0
    } else {
        1 + proof_dife_count(tail)
    }
}
""")
    vife_file = source / "value_information.rs"
    vife = vife_file.read_text()
    before = """        let Some(last_index) = data
            .iter()
            .take(MAX_VIFE_RECORDS + 1)
            .position(|byte| byte & 0x80 == 0)
        else {"""
    assert vife.count(before) == 1
    after = "        let Some(last_index) = proof_vife_find(data, MAX_VIFE_RECORDS + 1) else {"
    vife_file.write_text(vife.replace(before, after) + """

fn proof_vife_find(bytes: &[u8], remaining: usize) -> Option<usize> {
    if remaining == 0 {
        return None;
    }
    let Some((byte, tail)) = crate::proof_split_first(bytes) else {
        return None;
    };
    if *byte & 0x80 == 0 {
        return Some(0);
    }
    match proof_vife_find(tail, remaining - 1) {
        None => None,
        Some(i) => Some(i + 1),
    }
}
""")
elif mode in ("proof", "dif-proof", "vif-proof"):
    if mode != "vif-proof":
        dib = source
        dib_lean = dib.read_text()
        start = dib_lean.index("private abbrev predicate")
        end = dib_lean.index("theorem flag_correct", start)
        dib_lean = dib_lean[:start] + "def continued (byte : U8) : Bool := decide (128 ≤ byte.val)\n\n" + dib_lean[end:]
        start = dib_lean.index("def CountLaw")
        end = dib_lean.index("def splitAgrees", start)
        dib_lean = dib_lean[:start] + """def CountLaw : Prop :=
  ∀ data : Slice U8, proof_dife_count data ⦃ n => n.val = (data.val.takeWhile continued).length ⦄

""" + dib_lean[end:]
        start = dib_lean.index("  simp [flag, core.slice.Slice.iter,")
        end = dib_lean.index("\n  intro n count", start)
        dib_lean = dib_lean[:start] + "  simp [flag]\n  apply spec_bind (counted tail)" + dib_lean[end:]
        dib.write_text(dib_lean.replace("#print axioms predicate_correct\n", ""))
    if mode == "dif-proof":
        sys.exit(0)
    vif = source if mode == "vif-proof" else Path(rest[0])
    vif_lean = vif.read_text()
    start = vif_lean.index("def StandardScan")
    end = vif_lean.index("def extensionSpan", start)
    vif_lean = vif_lean[:start] + """def StandardScan : Prop :=
  ∀ data : Slice U8, ∃ found, proof_vife_find data 11#usize = ok found ∧
    found.map UScalar.val = findTerminator data.val

""" + vif_lean[end:]
    before = "  obtain ⟨cursor, taken, found, remaining, iter, take, position, count⟩ := scan data"
    assert vif_lean.count(before) == 1
    vif_lean = vif_lean.replace(before, "  obtain ⟨found, returned, count⟩ := scan data")
    before = "  simp only [ValueInformationFieldExtensions.new, iter, limit, take, position, bind_ok]"
    assert vif_lean.count(before) == 1
    vif.write_text(vif_lean.replace(before, "  simp only [ValueInformationFieldExtensions.new, limit, returned, bind_ok]"))
elif mode == "header":
    text = source.read_text()
    before = """  obtain ⟨_, _, afterIter⟩ := bind_returned returned
  obtain ⟨_, _, afterLimit⟩ := bind_returned afterIter
  obtain ⟨_, _, afterTake⟩ := bind_returned afterLimit
  obtain ⟨⟨position, _⟩, _, afterPosition⟩ := bind_returned afterTake"""
    assert text.count(before) == 1
    text = text.replace(before, """  obtain ⟨_, _, afterLimit⟩ := bind_returned returned
  obtain ⟨position, _, afterPosition⟩ := bind_returned afterLimit""")
    before = """      obtain ⟨_, _, afterIter⟩ := bind_returned afterExtension
      obtain ⟨_, _, afterTake⟩ := bind_returned afterIter
      obtain ⟨_, _, afterCount⟩ := bind_returned afterTake"""
    assert text.count(before) == 1
    text = text.replace(before, "      obtain ⟨_, _, afterCount⟩ := bind_returned afterExtension")
    source.write_text(text)
else:
    raise ValueError(mode)
