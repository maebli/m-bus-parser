import copy
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def only(values, description):
    matches = list(values)
    require(len(matches) == 1, f"Expected exactly one {description}")
    return matches[0]


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


def names(item):
    return tuple(piece["Ident"][0] for piece in item["item_meta"]["name"] if "Ident" in piece)


def tag(kind):
    return next(iter(kind)) if isinstance(kind, dict) else kind


def distribute_tail(body, block, position, switch):
    continuation = block[position + 1:]
    require(continuation[-1]["kind"] == "Return"
            and all(tag(statement["kind"]) in {"Assign", "Call", "StorageLive", "StorageDead", "Borrowck", "FakeRead"}
                    for statement in continuation[:-1]),
            "Expected a straight-line terminal continuation")
    duplicate = copy.deepcopy(continuation)
    fresh_id = 1 + max(node["id"] for node in nodes(body) if "id" in node and "span" in node)
    for node in nodes(duplicate):
        if "id" in node and "span" in node and ("statements" in node or "kind" in node):
            node["id"] = fresh_id
            fresh_id += 1
    switch["branches"][0]["statements"].extend(continuation)
    switch["branches"][1]["statements"].extend(duplicate)
    del block[position + 1:]


def distribute(crate):
    functions = {item["def_id"]: item for item in crate["fun_decls"] if item}
    manufacturer = only(
        (item for item in crate["type_decls"] if item and names(item) == ("wireless_mbus_link_layer", "ManufacturerId")),
        "ManufacturerId type",
    )
    try_from = only(
        (item for item in crate["trait_decls"] if item and names(item) == ("core", "convert", "TryFrom")),
        "TryFrom trait",
    )
    implementation = only(
        (item for item in crate["trait_impls"] if item and item["impl_trait"]["id"] == try_from["def_id"]
         and item["impl_trait"]["generics"]["types"][0]["Untagged"].get("Adt", {}).get("id") == manufacturer["def_id"]),
        "ManufacturerId TryFrom impl",
    )
    function = only(
        (item for item in functions.values()
         if names(item) == ("wireless_mbus_link_layer", "try_from")
         and len(item["item_meta"]["name"]) == 3
         and item["item_meta"]["name"][1] == {"Impl": {"Trait": implementation["def_id"]}}),
        "ManufacturerId TryFrom body",
    )
    input_type, = function["signature"]["inputs"]
    reference = input_type["Untagged"]["Ref"]
    byte_type = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}
    require(not function["signature"]["is_unsafe"] and reference[2] == "Shared"
            and reference[1]["Untagged"]["Slice"][0] == byte_type, "Expected a safe shared byte slice")
    structured = function["body"]["Structured"]
    require(structured["locals"]["arg_count"] == 1, "Expected a single slice argument")
    body = structured["body"]
    locals_ = {local["index"]: local for local in structured["locals"]["locals"]}
    switches = [
        (block["statements"], position, kind["Switch"])
        for block in nodes(body)
        for position, statement in enumerate(block.get("statements", []))
        if isinstance(kind := statement["kind"], dict)
        and "Switch" in kind and "Value" in kind["Switch"]["data"]["scrutinee"]
    ]
    ranges = [item for item in switches if item[1] and "Call" in item[0][item[1] - 1]["kind"]]
    block, position, switch = only(ranges, "device range test")
    if len(switches) == 2:
        outer_block, outer_pos, outer = only((item for item in switches if item[2] is not switch), "manufacturer guard")
        guard = outer["data"]
        require(len(outer["branches"]) == 2 and guard["fallback"] == 0
                and guard["branches"] == [[{"Untagged": [{"Bool": False}, {"Untagged": {"Scalar": "Bool"}}]}, 1]]
                and outer["branches"][0]["statements"] is block and position == len(block) - 1,
                "Expected manufacturer guard around the device range test")
        fallback = [entry["kind"] for entry in outer["branches"][1]["statements"]]
        require(len(fallback) == 1 and "Assign" in fallback[0]
                and locals_[fallback[0]["Assign"][0]["kind"]["Local"]]["name"] == "device_type_code",
                "Unexpected manufacturer fallback")
        distribute_tail(body, outer_block, outer_pos, outer)
    else:
        require(len(switches) == 1, "Unexpected device selection branches")
    value = switch["data"]["scrutinee"]["Value"]["Move"]
    call = block[position - 1]["kind"]["Call"]
    callee = call["call"]["func"]["Regular"]["kind"]["Fun"]
    require(names(functions[callee]) == ("core", "ops", "range", "contains") and call["dest"] == value,
            "Expected the RangeInclusive::contains result as switch condition")
    cases = switch["data"]["branches"]
    require(len(cases) == 1 and cases[0][1] == 1 and switch["data"]["fallback"] == 0
            and value["ty"] == {"Untagged": {"Scalar": "Bool"}}
            and cases[0][0]["Untagged"] == [{"Bool": False}, value["ty"]]
            and len(switch["branches"]) == 2, "Expected exactly the two Boolean outcomes")
    selected, other = [
        [statement["kind"]["Assign"] for statement in branch["statements"] if "Assign" in statement["kind"]]
        for branch in switch["branches"]
    ]
    require(all(tag(statement["kind"]) in {"Assign", "StorageLive", "StorageDead"}
                for branch in switch["branches"] for statement in branch["statements"]),
            "Unexpected statement in device selection")
    require(len(selected) == 3 and len(other) == 1, "Unexpected device selection assignments")
    ordinary, copy_device = other[0]
    require(locals_[ordinary["kind"]["Local"]]["name"] == "device_type_code"
            and ordinary["ty"] == byte_type
            and locals_[copy_device["Use"][0]["Copy"][0]["kind"]["Local"]]["name"] == "device_byte",
            "Unexpected ordinary device assignment")
    require(selected[0][1] == copy_device and selected[2][0] == ordinary, "Mismatched device locals")
    shift = selected[1][1]["BinaryOp"]
    mask = selected[2][1]["BinaryOp"]
    require(shift[0] == {"Shr": "Panic"} and shift[1] == {"Move": selected[0][0]}
            and shift[2]["Const"]["Untagged"][0] == {"Integer": {"Signed": ["I32", "4"]}},
            "Unexpected device shift")
    require(mask[0] == "BitAnd" and mask[1] == {"Move": selected[1][0]}
            and mask[2]["Const"]["Untagged"][0] == {"Integer": {"Unsigned": ["U8", "15"]}},
            "Unexpected device mask")

    distribute_tail(body, block, position, switch)


if __name__ == "__main__":
    source, target = sys.argv[1:]
    with open(source) as file:
        document = json.load(file)
    distribute(document["translated"])
    with open(target, "w") as file:
        json.dump(document, file)
