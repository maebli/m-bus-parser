import csv
import json
import re
import sys
import tarfile
from collections import Counter
from difflib import SequenceMatcher
from pathlib import Path


def inventory(root, crates):
    functions = {}
    files = {}
    for crate in crates:
        report = root / "target/doc" / (crate.replace("-", "_") + ".json")
        for item in json.loads(report.read_text())["index"].values():
            span = item["span"]
            if item["crate_id"] != 0 or not span or "function" not in item["inner"]:
                continue
            filename = span["filename"]
            line, column = span["begin"]
            end, _ = span["end"]
            if filename not in files:
                files[filename] = (root / filename).read_text().splitlines()
            source = files[filename][line - 1 : end]
            name = item["name"]
            if not re.search(rf"\bfn\s+{re.escape(name)}\b", source[0][column - 1 :]):
                continue
            if (filename, line) in functions:
                raise ValueError(f"Ambiguous function at {filename}:{line}")
            functions[filename, line] = (name, source)
    return functions


def evidence(directory):
    references = {}
    for row in (directory / "references.tsv").read_text().splitlines():
        location, symbol, theorem = row.split("\t")
        match = re.match(r"Source: '([^']+)', lines (\d+):", location)
        if match:
            key = match[1], int(match[2])
            if key not in references or theorem:
                references[key] = symbol, theorem
    if not references:
        raise ValueError(f"No Lean references in {directory}")
    return references


def function_lines(original, projected):
    def signature(line):
        line = line.replace("parse_strict_wired_afl(", "parse_strict_afl(")
        line = line.replace("parse_strict_wireless_afl(", "parse_strict_afl(")
        return re.sub(r"(\bfn \w+).*", r"\1", line)

    before = [signature(line) for line in original]
    after = [signature(line) for line in projected]
    alignment = SequenceMatcher(None, before, after, autojunk=False)
    positions = {}
    for start, target, length in alignment.get_matching_blocks():
        for offset in range(length):
            positions[start + offset] = target + offset
    for index, line in enumerate(original):
        if "fn " not in line:
            continue
        if original.count(line) == projected.count(line) == 1:
            positions[index] = projected.index(line)
        elif before.count(before[index]) == after.count(before[index]) == 1:
            positions[index] = after.index(before[index])
    return positions


def match_sources(root, functions, directory):
    references = evidence(directory)
    matched = {}
    with tarfile.open(directory / "sources.tar") as archive:
        for filename in sorted({path for path, _ in functions}):
            original = (root / filename).read_text().splitlines()
            projected = archive.extractfile(filename).read().decode().splitlines()
            for start, index in function_lines(original, projected).items():
                key = filename, start + 1
                reference = references.get((filename, index + 1))
                if key not in functions or not reference:
                    continue
                name, body = functions[key]
                symbol, theorem = reference
                method = symbol.rsplit(".", 1)[-1]
                if method in ("parse_strict_wired_afl", "parse_strict_wireless_afl"):
                    method = "parse_strict_afl"
                if method != name:
                    continue
                unchanged = projected[index : index + len(body)] == body
                matched[key] = ("unchanged" if unchanged else "projected", symbol, theorem)
    if not matched:
        raise ValueError(f"No Rust functions matched in {directory}")
    return matched


def report(directory, root, crates):
    functions = inventory(root, crates)
    suites = {
        "wired": match_sources(root, functions, directory),
        "wireless": match_sources(root, functions, directory / "wireless"),
        "observers": match_sources(root, functions, directory / "observers"),
    }
    counts = Counter()
    with (directory / "coverage.csv").open("w", newline="") as output:
        writer = csv.writer(output)
        columns = ["file", "line", "function", "evidence"]
        for suite in suites:
            columns.extend([f"{suite} source", f"{suite} symbol", f"{suite} theorem"])
        writer.writerow(columns)
        for key, (name, _) in sorted(functions.items()):
            matches = [suite.get(key, ("", "", "")) for suite in suites.values()]
            if any(theorem for _, _, theorem in matches):
                kind = "statement"
            elif any(symbol for _, symbol, _ in matches):
                kind = "dependency"
            else:
                kind = "unmatched"
            counts[kind] += 1
            writer.writerow([*key, name, kind, *(field for match in matches for field in match)])
    print(
        f"{directory.name}: {len(functions)} Rust functions, {counts['statement']} in statements, "
        f"{counts['dependency']} dependencies only, {counts['unmatched']} unmatched"
    )


if __name__ == "__main__":
    report(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:])
