import hashlib
import re
import sys
from pathlib import Path


def link(source, core, with_last=True):
    macros = (core / "slice/iter/macros.rs").read_text()
    fold = "            fn fold<B, F>(self, init: B, mut f: F) -> B"
    last = """pub const fn last(&self) -> Option<&T> {
        if let [.., last] = self { Some(last) } else { None }
    }"""
    if macros.count(fold) != 1 or last not in (core / "slice/mod.rs").read_text():
        raise ValueError("Unexpected slice iterator or last implementation")
    body = macros.split(fold, 1)[1].split("\n            }", 1)[0]
    if hashlib.sha256(body.encode()).hexdigest() != "cd96c6adeb1194e50a481dfd966d9c6a6b92017a1986bf42d4d31de15d68d329":
        raise ValueError("Unexpected slice fold implementation")
    external = """axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
  {T : Type _} {B : Type _} {F : Type _} (opsfunctionFnMutFPairBSharedATBInst :
  core.ops.function.FnMut F (B × T) B) :
  core.slice.iter.Iter T → B → F → Result B"""
    target = """def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
  {T B F : Type _} (f : core.ops.function.FnMut F (B × T) B) :
  core.slice.iter.Iter T → B → F → Result B := TrustedRustStdModel.sliceFold f"""
    last_decl = "axiom core.slice.Slice.last {T : Type _} : Slice T → Result (Option T)"
    if source.count(external) != 1 or source.count(last_decl) != int(with_last):
        raise ValueError("Unexpected wired standard-library declarations")
    closure = r"(def m_bus_application_layer\.value_information\.(?:proof_main_head_3|nested_main_vife_info|orthogonal_chain)\.closure :=\s+)Unit\b"
    source = re.sub(closure, r"\g<1>_root_.Unit", source)
    source = source.replace(external, target)
    if with_last:
        source = source.replace(
            last_decl, "def core.slice.Slice.last {T : Type _} : Slice T → Result (Option T) := TrustedRustStdModel.sliceLast"
        )
    return source


def link_string_equality(source, core):
    rust = """fn eq(&self, other: &str) -> bool {
        self.as_bytes() == other.as_bytes()
    }"""
    implementation = (core / "str/traits.rs").read_text().partition("const impl PartialEq for str {")[2].partition("\n}")[0]
    declaration = "axiom Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool"
    if implementation.count(rust) != 1 or source.count(declaration) != 1:
        raise ValueError("Unexpected Rust string equality implementation or declaration")
    return source.replace(declaration, "def Str.Insts.CoreCmpPartialEqStr.eq (a b : Str) : Result Bool := ok (decide (a.val = b.val))")


if __name__ == "__main__":
    generated, core = map(Path, sys.argv[1:3])
    source = generated.read_text()
    if sys.argv[3:] != ["--string-equality-only"]:
        source = link(source, core, sys.argv[3:] not in (["--wireless-descriptors"], ["--slice-fold-only"]))
    if sys.argv[3:] in (["--nested-ell"], ["--string-equality-only"], ["--wireless-descriptors"]):
        source = link_string_equality(source, core)
    generated.write_text(source)
