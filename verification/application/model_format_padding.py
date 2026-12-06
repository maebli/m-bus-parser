import sys
from pathlib import Path


def link(generated, rust_core):
    source = (rust_core / "slice/iter/macros.rs").read_text()
    implementation = """fn any<F>(&mut self, mut f: F) -> bool
            where
                Self: Sized,
                F: FnMut(Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if f(x) {
                        return true;
                    }
                }
                false
            }"""
    if source.count(implementation) != 1:
        raise ValueError("Unexpected Rust slice iterator predicate loop")
    model = generated.read_text()
    external = """axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T))"""
    if model.count(external) != 1:
        raise ValueError("Unexpected slice iterator predicate declaration")
    definition = """def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T F : Type _} (predicate : core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  TrustedRustStdModel.sliceAny predicate"""
    generated.write_text(model.replace(external, definition))


if __name__ == "__main__":
    link(*map(Path, sys.argv[1:]))
