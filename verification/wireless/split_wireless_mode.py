import copy
import json
from pathlib import Path
import sys


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


def exactly_one(values, name):
    matches = list(values)
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one {name}, found {len(matches)}")
    return matches[0]


def split_mode(crate):
    functions = crate["translated"]["fun_decls"]
    parser = exactly_one(
        (function for function in functions if function
         and function["item_meta"]["name"][0] == {"Ident": ["wireless_mbus_link_layer", 0]}
         and function["item_meta"]["name"][-1] == {"Ident": ["parse", 0]}
         and any("Impl" in part for part in function["item_meta"]["name"])),
        "wireless frame parser",
    )
    owner = parser["item_meta"]["name"][1]["Impl"]["Ty"]["skip_binder"]["Untagged"]["Adt"]["id"]
    owner_name = crate["translated"]["type_decls"][owner]["item_meta"]["name"]
    if owner_name != [{"Ident": ["wireless_mbus_link_layer", 0]}, {"Ident": ["WirelessFrame", 0]}]:
        raise ValueError("Expected WirelessFrame::parse")
    definition = parser["body"]["Structured"]
    parameters = definition["locals"]
    mode = parameters["locals"][2]
    boolean = {"Untagged": {"Scalar": "Bool"}}
    if (parameters["arg_count"] != 2 or mode["name"] != "detect_trailing_crc"
            or mode["ty"] != boolean or mode["mutable"] or mode["index"] != 2):
        raise ValueError("Expected an immutable trailing-CRC Boolean parameter")
    body = definition["body"]
    place = {"kind": {"Local": 2}, "ty": boolean}
    exactly_one((item for item in nodes(body) if item == place), "direct access to the mode")
    access = exactly_one(
        (item for item in nodes(body) if item.get("Copy", [None])[0] == place),
        "copy of the mode",
    )
    branches = []
    for selected in (True, False):
        branch = copy.deepcopy(body)
        read = exactly_one((item for item in nodes(branch) if item == access), "mode read")
        read.clear()
        read["Const"] = {"Untagged": [{"Bool": selected}, boolean]}
        branches.append(branch)
    switch = {
        "data": {
            "scrutinee": {"Value": copy.deepcopy(access)},
            "branches": [[{"Untagged": [{"Bool": False}, boolean]}, 1]],
            "fallback": 0,
        },
        "branches": branches,
    }
    body["statements"] = [{
        "span": body["span"], "id": 0, "kind": {"Switch": switch}, "comments_before": []
    }]
    for index, item in enumerate(node for node in nodes(body) if "id" in node and "span" in node):
        item["id"] = index


if __name__ == "__main__":
    source, destination = map(Path, sys.argv[1:])
    crate = json.loads(source.read_text())
    split_mode(crate)
    destination.write_text(json.dumps(crate))
