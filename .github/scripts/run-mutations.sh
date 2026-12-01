set -eu

results=$1
shift
status=0
cargo mutants "$@" --output "$results" || status=$?

case "$status" in
  0)
    if [[ ! -f "$results/mutants.out/mutants.json" ]]; then
      mkdir -p "$results"
      touch "$results/no-mutations"
    fi
    ;;
  2|3) test -s "$results/mutants.out/outcomes.json" ;;
  *) exit "$status" ;;
esac
