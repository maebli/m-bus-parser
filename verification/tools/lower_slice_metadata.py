import copy
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(values, description):
    candidates = list(values)
    require(len(candidates) == 1, f"Expected exactly one {description}")
    return candidates[0]


def nodes(value, skip=()):
    if isinstance(value, dict):
        yield value
        for key, child in value.items():
            if key not in skip:
                yield from nodes(child, skip)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child, skip)


def name(function):
    return tuple(
        piece["Ident"][0] for piece in function["item_meta"]["name"] if "Ident" in piece
    )


def lower(crate, selection, owner=None):
    selected = {
        "complete-wired": (("m_bus_parser", "mbus_data", "parse_complete_wired_frame"), ("wired_mbus_link_layer", "validate_checksum"), 0),
        "wireless-format": (("m_bus_application_layer", "compact", "parse"), ("m_bus_application_layer", "extended_link_layer", "parse_format_i"), 2),
        "wired-format": (("m_bus_application_layer", "compact", "parse"), ("wired_mbus_link_layer", "validate_checksum"), 2),
        "compact-header": (("m_bus_application_layer", "compact", "parse"), ("m_bus_application_layer", "data_information", "data_size"), 2),
    }
    path, template_path, expected_reads = selected[selection]
    functions = [function for function in crate["fun_decls"] if function]
    length = unique((function for function in functions if name(function) == ("core", "slice", "len")), "Slice::len")
    types = {
        entry[0]: entry[1]
        for node in nodes(crate)
        if isinstance(entry := node.get("Value"), list)
        and isinstance(entry[1], dict)
        and entry[1].keys() & {"Adt", "Ref", "Slice", "Scalar"}
    }

    def resolve(ty):
        if "Value" in ty:
            return ty["Value"][1]
        if "Deduplicated" in ty:
            return types[ty["Deduplicated"]]
        require(set(ty) == {"Untagged"}, "Unexpected undeduplicated type")
        return ty["Untagged"]

    def owner_type(function):
        impl = unique(
            (part["Impl"]["Ty"] for part in function["item_meta"]["name"]
             if "Ty" in part.get("Impl", {})),
            "inherent implementation",
        )
        require(impl["kind"] == "InherentImplBlock", "Expected an inherent implementation")
        self_type = resolve(impl["skip_binder"]).get("Adt")
        require(self_type is not None, "Expected an ADT receiver")
        return name(crate["type_decls"][self_type["id"]])

    functions_with_name = (function for function in functions if name(function) == path)
    if owner is not None:
        functions_with_name = (
            function for function in functions_with_name
            if owner_type(function) == ("m_bus_application_layer", "compact", owner)
        )
    function = unique(functions_with_name, ".".join(path))

    def shared_byte_slice(ty):
        reference = resolve(ty).get("Ref")
        if reference is None or reference[2] != "Shared":
            return False
        slice_type = resolve(reference[1]).get("Slice")
        return slice_type is not None and resolve(slice_type[0]) == {"Scalar": {"Integer": {"Unsigned": "U8"}}}

    def usize(ty):
        return resolve(ty) == {"Scalar": {"Integer": {"Unsigned": "Usize"}}}

    structured = function["body"]["Structured"]
    body = structured["body"]
    locals_ = structured["locals"]["locals"]
    require(structured["locals"]["arg_count"] == 1, "Expected one slice argument")
    require(locals_[1]["index"] == 1 and not locals_[1]["mutable"], "Expected an immutable slice argument")
    require(shared_byte_slice(locals_[1]["ty"]), "Expected a shared u8 slice argument")
    require(not length["signature"]["is_unsafe"] and usize(length["signature"]["output"]), "Unexpected Slice::len signature")

    metadata_candidates = []
    for position, statement in enumerate(body["statements"]):
        kind = statement["kind"]
        if isinstance(kind, dict) and (assignment := kind.get("Assign")):
            destination, operation = assignment
            use = operation.get("Use")
            if use and (operand := use[0].get("Copy")):
                projection = operand[0]["kind"].get("Projection")
                if projection and projection[1] == "PtrMetadata":
                    metadata_candidates.append((position, statement, destination, operand))
    position, statement, destination, operand = unique(metadata_candidates, "leading slice metadata read")
    metadata, copy_trait = operand
    reference, _ = metadata["kind"]["Projection"]
    require(reference["kind"] == {"Local": 1} and shared_byte_slice(reference["ty"]), "Expected metadata of the input slice")
    require(usize(metadata["ty"]) and usize(destination["ty"]), "Expected usize metadata and destination")
    require("Local" in destination["kind"], "Expected a local metadata destination")
    following = body["statements"][position + 1]["kind"]["Assign"][1]
    require(following == {"Use": [{"Move": destination}, "Yes"]}, "Unexpected first use of the metadata local")

    subtractions = [
        (index, operation)
        for index, original in enumerate(body["statements"])
        if isinstance(kind := original["kind"], dict)
        and (assignment := kind.get("Assign"))
        and (operation := assignment[1].get("BinaryOp"))
        and len(operation) == 3 and operation[1] == {"Read": metadata}
    ]
    require(len(subtractions) == expected_reads, "Unexpected later reads of the slice metadata")
    for index, operation in subtractions:
        require(index > position and operation[0] == {"Sub": "UB"}, "Expected subtraction from the same metadata")

    reborrows = [
        assignment
        for node in nodes(body)
        if (assignment := node.get("Assign"))
        and (borrow := assignment[1].get("Ref"))
        and borrow["place"]["kind"] == {"Projection": [reference, "Deref"]}
        and borrow["kind"] == "Shared"
        and borrow["ptr_metadata"] == {"Read": metadata}
        and shared_byte_slice(assignment[0]["ty"])
    ]
    require(bool(reborrows), "Expected an existing reborrow of the input slice")
    borrow_destination, borrow = copy.deepcopy(reborrows[0])
    original_local = locals_[borrow_destination["kind"]["Local"]]
    require(resolve(original_local["ty"])["Ref"][0] == "Erased", "Expected an erased temporary borrow region")
    fresh_local = len(locals_)
    require(all(local["index"] == index for index, local in enumerate(locals_)), "Unexpected local numbering")
    locals_.append(dict(original_local, index=fresh_local))
    borrow_destination["kind"] = {"Local": fresh_local}
    length_index = len(locals_)
    original_length = locals_[destination["kind"]["Local"]]
    locals_.append(dict(original_length, index=length_index))
    length_local = dict(destination, kind={"Local": length_index})
    for _, operation in subtractions:
        operation[1] = {"Read": length_local}

    next_id = max(node["id"] for node in nodes(body) if isinstance(node.get("id"), int)) + 1

    def fresh_id():
        nonlocal next_id
        result = next_id
        next_id += 1
        return result

    def new_statement(kind):
        return {"span": statement["span"], "id": fresh_id(), "kind": kind, "comments_before": []}

    element_type = resolve(resolve(reference["ty"])["Ref"][1])["Slice"][0]
    template = unique((
        node["Call"] for source in functions if name(source) == template_path for node in nodes(source["body"])
        if node.get("Call", {}).get("call", {}).get("func", {}).get("Regular", {}).get("kind") == {"Fun": length["def_id"]}
    ), "compiler-extracted Slice::len call")
    require(
        len(template["call"]["args"]) == 1
        and template["call"]["safety"] == "Inherit"
        and usize(template["dest"]["ty"]),
        "Unexpected Slice::len call",
    )
    require(
        len(template["call"]["func"]["Regular"]["generics"]["types"]) == 1
        and resolve(template["call"]["func"]["Regular"]["generics"]["types"][0]) == resolve(element_type),
        "Unexpected Slice::len element type",
    )
    call = copy.deepcopy(template)
    call["call"]["func"]["Regular"]["generics"]["regions"] = ["Erased"]
    call["call"]["args"] = [{"Move": borrow_destination}]
    call["dest"] = length_local
    call["on_unwind"] = {
        "span": statement["span"],
        "id": fresh_id(),
        "statements": [new_statement("UndefinedBehavior")],
    }
    statement["kind"] = {"Call": call}
    body["statements"][position:position + 1] = [
        new_statement({"StorageLive": length_index}),
        new_statement({"StorageLive": fresh_local}),
        new_statement({"Assign": [borrow_destination, borrow]}),
        statement,
        new_statement({"StorageDead": fresh_local}),
        new_statement({"Assign": [destination, {"Use": [{"Copy": [length_local, copy_trait]}, "Yes"]}]}),
    ]
    require(
        all(node.get("Projection", [None, None])[1] != "PtrMetadata" for node in nodes(body, skip=("ptr_metadata",))),
        "Unexpected remaining slice metadata expression",
    )


if __name__ == "__main__":
    selection, source, target = sys.argv[1:]
    with open(source) as file:
        document = json.load(file)
    combined = {
        "compact-and-format": "compact-header",
        "wired-compact-and-format": "wired-format",
        "wireless-compact-and-format": "wireless-format",
    }
    if selection in combined:
        parser = combined[selection]
        for owner in ("CompactFrame", "FormatFrame"):
            lower(document["translated"], parser, owner)
    else:
        lower(document["translated"], selection)
    with open(target, "w") as file:
        json.dump(document, file)
