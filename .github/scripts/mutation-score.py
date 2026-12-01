import json
import sys
from fractions import Fraction
from pathlib import Path


def results(directory):
    if (directory / "no-mutations").is_file():
        return 0, 0

    directory = directory / "mutants.out"
    planned = json.loads((directory / "mutants.json").read_text())
    if not planned:
        return 0, 0

    outcome = json.loads((directory / "outcomes.json").read_text())
    caught = outcome["caught"]
    uncaught = outcome["missed"] + outcome["timeout"]
    if caught + uncaught + outcome["unviable"] != len(planned):
        raise ValueError(f"Incomplete mutation results in {directory}")
    return caught, uncaught


def main():
    pr_number, artifact_root = sys.argv[1:]
    baseline_file = Path(__file__).with_name("mutation-baselines.json")
    baselines = json.loads(baseline_file.read_text())
    minimum = Fraction(baselines.get(pr_number, "1"))
    caught = uncaught = 0
    for shard in range(4):
        root = Path(artifact_root) / f"mutation-results-{shard}"
        targets = [root / "native"]
        if (root / "wasm").exists():
            targets.append(root / "wasm")
        for target in targets:
            shard_caught, shard_uncaught = results(target)
            caught += shard_caught
            uncaught += shard_uncaught

    viable = caught + uncaught
    if viable:
        rate = Fraction(caught, viable)
        print(
            f"Caught {caught}/{viable} viable mutations ({float(rate):.2%}). "
            f"Required {minimum} ({float(minimum):.2%})."
        )
        if rate < minimum:
            sys.exit("The mutation catch rate is below its baseline.")
    else:
        print("No viable mutations on changed lines.")


if __name__ == "__main__":
    main()
