import sys
from pathlib import Path


source, core = map(Path, sys.argv[1:])
iterator = (core / "iter/traits/iterator.rs").read_text()
assert """    fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
    where
        Self: Sized,
        F: [const] FnMut(B, Self::Item) -> R + [const] Destruct,
        R: [const] Try<Output = B>,
    {
        let mut accum = init;
        while let Some(x) = self.next() {
            accum = f(accum, x)?;
        }
        try { accum }
    }""" in iterator
assert """    fn any<F>(&mut self, f: F) -> bool
    where
        Self: Sized,
        F: FnMut(Self::Item) -> bool,
    {
        #[inline]
        fn check<T>(mut f: impl FnMut(T) -> bool) -> impl FnMut((), T) -> ControlFlow<()> {
            move |(), x| {
                if f(x) { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
            }
        }

        self.try_fold((), check(f)) == ControlFlow::Break(())
    }""" in iterator

flow = (core / "ops/control_flow.rs").read_text()
assert """const impl<B, C> ops::Try for ControlFlow<B, C> {
    type Output = C;
    type Residual = ControlFlow<B, !>;

    #[inline]
    fn from_output(output: Self::Output) -> Self {
        ControlFlow::Continue(output)
    }

    #[inline]
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            ControlFlow::Continue(c) => ControlFlow::Continue(c),
            ControlFlow::Break(b) => ControlFlow::Break(ControlFlow::Break(b)),
        }
    }
}""" in flow
assert """const impl<B, C> ops::FromResidual<ControlFlow<B, !>> for ControlFlow<B, C> {
    #[inline]
    fn from_residual(residual: ControlFlow<B, !>) -> Self {
        match residual {
            ControlFlow::Break(b) => ControlFlow::Break(b),
        }
    }
}""" in flow

text = source.read_text()
start = text.index("impl Iterator for ValueLabels<'_> {")
end = text.index("\n}\n", start)
assert "fn try_fold" not in text[start:end]
assert "fn any" not in text[start:end]
before = "        self.labels().any(|item| item == label)"
assert text.count(before) == 1
after = "        proof_label_any(self.labels(), label)"
helper = """
fn proof_label_any(mut labels: ValueLabels<'_>, label: ValueLabel) -> bool {
    match labels.next() {
        None => false,
        Some(item) => {
            if item == label {
                true
            } else {
                proof_label_any(labels, label)
            }
        }
    }
}
"""
updated = text.replace(before, after)
insert = updated.index("\n#[cfg(feature", updated.index("impl core::fmt::Debug for ValueLabels"))
source.write_text(updated[:insert] + "\n" + helper + updated[insert:])
