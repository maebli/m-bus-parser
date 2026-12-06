import json
import os
import sys
from pathlib import Path


steps = {
    "Wired frame structure and checksum": "wired",
    "Wireless Format A CRC": "format-a",
    "OMS CI membership and direction": "oms-ci",
}
run_id = int(os.environ["GITHUB_RUN_ID"])
revision = os.environ["GITHUB_SHA"]
job, = (
    job for job in json.load(sys.stdin)["jobs"]
    if job["name"] == "Lean validation proofs" and job["conclusion"] == "success"
    and job["run_id"] == run_id and job["head_sha"] == revision
)
url = f'https://github.com/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{run_id}/job/{int(job["id"])}'
links = {
    steps[step["name"]]: f'{url}#step:{int(step["number"])}:1'
    for step in job["steps"] if step["name"] in steps and step["conclusion"] == "success"
}
if set(links) != set(steps.values()):
    raise ValueError("Missing a successful Lean check")
links["summary"] = url
page = Path("docs/index.html")
template = '<script type="application/json" id="lean-runs">{}</script>'
html = page.read_text()
if html.count(template) != 1:
    raise ValueError("Expected one Lean results placeholder")
page.write_text(html.replace(template, template.replace("{}", json.dumps(links))))
