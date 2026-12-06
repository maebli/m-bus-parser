set -euo pipefail

aeneas="$RUNNER_TEMP/aeneas"
lean="$RUNNER_TEMP/lean-4.36.0-linux"
curl -fsSL --retry 3 https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.02-c5d8af8/aeneas-linux-x86_64.tar.gz -o "$RUNNER_TEMP/aeneas.tar.gz"
curl -fsSL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst -o "$RUNNER_TEMP/lean.tar.zst"
cd "$RUNNER_TEMP"
sha256sum --check <<'SUMS'
626a14da2fae9a0e6e17a3db8c7b9666cbcb0630bbfbc9cfe55d6042fa9b34d1  aeneas.tar.gz
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  lean.tar.zst
SUMS
mkdir -p "$aeneas"
tar -xzf aeneas.tar.gz -C "$aeneas"
tar --zstd -xf lean.tar.zst
rm aeneas.tar.gz lean.tar.zst
rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev,rust-src,llvm-tools-preview

export PATH="$lean/bin:$PATH"
cd "$aeneas/backends/lean"
mapfile -t modules < <(find Aeneas AeneasMeta -name '*.lean' -exec \
    sed -nE 's/^((public|private|meta) )*import (all )?(Mathlib\.[A-Za-z0-9_.]+).*/\4/p' {} + | sort -u)
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${modules[@]}" Mathlib.Tactic.FinCases
lake build Batteries.Data.BitVec.Lemmas
echo "$lean/bin" >> "$GITHUB_PATH"
{
    echo "AENEAS_HOME=$aeneas"
    echo "LEAN_PATH=$GITHUB_WORKSPACE/target/proofs:$(lake env printenv LEAN_PATH)"
} >> "$GITHUB_ENV"
