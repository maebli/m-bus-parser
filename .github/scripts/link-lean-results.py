import json
import os
import re
import sys
from pathlib import Path


steps = {"Wired frame structure and checksum", "Wireless Format A CRC", "OMS CI membership and direction"}
run_id = int(os.environ["GITHUB_RUN_ID"])
revision = os.environ["GITHUB_SHA"]
job, = (
    job for job in json.load(sys.stdin)["jobs"]
    if job["name"] == "Lean validation proofs" and job["conclusion"] == "success"
    and job["run_id"] == run_id and job["head_sha"] == revision
)
url = f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{run_id}/job/{int(job["id"])}'
checked = {step["name"] for step in job["steps"] if step["conclusion"] == "success"}
if not steps <= checked:
    raise ValueError("Missing a successful Lean check")
page = Path("docs/index.html")
template = '<script type="application/json" id="lean-runs">{}</script>'
html = page.read_text()
if html.count(template) != 1:
    raise ValueError("Expected one Lean results placeholder")
source_data = re.search(r'<script type="application/json" id="lean-sources">(.*?)</script>', html, re.S)
rules = json.loads(source_data[1])
sources = {}
for rule, target in rules.items():
    file, theorem = target.split("#")
    path = Path("verification") / file
    declaration = re.compile(rf"^theorem {re.escape(theorem)}\b")
    line, = (n for n, text in enumerate(path.read_text().splitlines(), 1) if declaration.match(text))
    sources[rule] = f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/blob/{revision}/{path}#L{line}'
links = {"summary": url, "sources": sources}
page.write_text(html.replace(template, template.replace("{}", json.dumps(links))))
