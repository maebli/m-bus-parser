from pathlib import Path
import re
import sys


UNSIGNED_FLOAT_SIGNATURE = "axiom data_information.proof_unsigned_integer_float : Std.U64 → Result F64"
ASSUME_SIGNATURE = "axiom core.intrinsics.assume : Bool → Result Unit"
EXTERNAL_SIGNATURES = (
    ASSUME_SIGNATURE,
    "axiom F64.Insts.CoreConvertFromF32.from : F32 → Result F64",
    "axiom core.f32.F32.from_be_bytes : Array Std.U8 4#usize → Result F32",
    "axiom core.f32.F32.from_le_bytes : Array Std.U8 4#usize → Result F32",
    "axiom core.num.I64.pow : Std.I64 → Std.U32 → Result Std.I64",
    "axiom core.slice.Slice.first {T : Type _} : Slice T → Result (Option T)",
    "axiom data_information.proof_bcd_signed_number : Std.U64 → Std.I32 → Result F64",
    "axiom data_information.proof_bcd_float_sign : F64 → Std.I32 → Result F64",
    "axiom data_information.proof_bcd_start : Result (F64 × F64)",
    "axiom data_information.proof_bcd_accumulate : F64 → F64 → Std.U8 → Result (F64 × F64)",
    "axiom data_information.proof_wide_sign : F64 → Bool → Result F64",
    "axiom data_information.proof_float_zero : Result F64",
    "axiom data_information.proof_wide_step : F64 → Std.U8 → Result F64",
    "axiom data_information.proof_narrow_float : Std.I64 → Result F64",
)
AUXILIARY = (
    ("data_information.bcdSignedNumber", "data_information.proof_bcd_signed_number"),
    ("data_information.bcdFloatSign", "data_information.proof_bcd_float_sign"),
    ("data_information.bcdAccumulate", "data_information.proof_bcd_accumulate"),
)


def declarations(text, keyword):
    found = {}
    namespace = []
    for block in re.split(r"\n\n+", text):
        for text_line in block.splitlines():
            if text_line.startswith("namespace "):
                namespace.append(text_line.removeprefix("namespace "))
            elif text_line.startswith("end "):
                if namespace and namespace[-1] == text_line.removeprefix("end "):
                    namespace.pop()
        declaration = re.search(r"(?m)^" + keyword + r" ([^\s:]+)[\s\S]*", block)
        if declaration:
            name = ".".join([n for n in namespace if n != "m_bus_application_layer"] + [declaration[1]])
            found[name] = declaration[0].replace(keyword + " " + declaration[1],
                keyword + " " + name, 1)
    return found


def link_signatures(model, definitions, signatures):
    for target in signatures:
        name = target.split()[1]
        replacement = definitions[name]
        matches = list(re.finditer(r"(?m)^" + r"\s+".join(re.escape(token) for token in target.split()) + r"$", model))
        if len(matches) != 1:
            raise ValueError(f"Unexpected external declaration for {name}")
        match = matches[0]
        model = model[:match.start()] + replacement + model[match.end():]
    return model


def link(model, implementations):
    definitions = declarations(implementations, "def")
    model = link_signatures(model, definitions, EXTERNAL_SIGNATURES)
    for helper, callee in AUXILIARY:
        target = "def " + callee
        if model.count(target) != 1:
            raise ValueError(f"Expected one declaration for {callee}")
        attribute = model.rfind("\n\n", 0, model.index(target))
        model = model[:attribute] + "\n\n" + definitions[helper] + model[attribute:]
    return model



def link_real32(model, implementations):
    definitions = declarations(implementations, "def")
    signatures = tuple(signature for signature in EXTERNAL_SIGNATURES if
        signature.split()[1].startswith(("core.f32.F32.", "F64.Insts.CoreConvertFromF32.")))
    if definitions.keys() != {signature.split()[1] for signature in signatures}:
        raise ValueError("Unexpected Rust Real32Bit floating externals")
    if model.count("abbrev F32 := Float32") != 1 or model.count("abbrev F64 := Float") != 1:
        raise ValueError("Unexpected extracted floating types")
    return link_signatures(model, definitions, signatures)

def link_wired_integers(model, implementations):
    definitions = declarations(implementations, "def")
    required = {
        "core.num.I64.pow", "data_information.proof_wide_sign", "data_information.proof_float_zero",
        "data_information.proof_wide_step", "data_information.proof_narrow_float",
    }
    if definitions.keys() != required:
        raise ValueError("Unexpected Rust integer externals")
    for signature in EXTERNAL_SIGNATURES:
        name = signature.split()[1]
        if name not in definitions:
            continue
        qualified = "m_bus_application_layer." + name if name.startswith("data_information.") else name
        definition = definitions.pop(name).replace("def " + name, "def " + qualified, 1)
        definition = definition.replace("m_bus_application_layer.F64", "F64")
        model = link_signatures(model, {qualified: definition}, (signature.replace(name, qualified, 1),))
    if definitions:
        raise ValueError(f"Unexpected integer definitions: {list(definitions)}")
    return model


def link_wired_bcd(model, implementations):
    definitions = declarations(implementations, "def")

    def qualify(text):
        return text.replace("data_information.", "m_bus_application_layer.data_information.")

    for signature in EXTERNAL_SIGNATURES:
        name = signature.split()[1]
        if name.startswith("data_information.proof_bcd_"):
            model = link_signatures(model, {qualify(name): qualify(definitions[name])}, (qualify(signature),))
    for helper, callee in AUXILIARY:
        target = "def " + qualify(callee)
        if model.count(target) != 1:
            raise ValueError(f"Expected one declaration for {callee}")
        attribute = model.rindex("\n\n", 0, model.index(target))
        model = model[:attribute] + "\n\n" + qualify(definitions[helper]) + model[attribute:]
    return model


if __name__ == "__main__":
    args = sys.argv[1:]
    assume_only = args[0] == "--assume-only"
    wired_integers = args[0] == "--wired-integers"
    wired_bcd = args[0] == "--wired-bcd"
    real32 = args[0] == "--real32"
    unsigned_float = args[0] in ("--unsigned-float", "--wired-unsigned-float")
    model, *implementations = map(Path, args[1:] if assume_only or wired_integers or wired_bcd or real32 or unsigned_float else args)
    definitions = "\n\n".join(path.read_text() for path in implementations)
    source = model.read_text()
    if assume_only:
        replacement = declarations(definitions, "def")
        source = link_signatures(source, replacement, (ASSUME_SIGNATURE,))
    elif unsigned_float:
        replacement = declarations(definitions, "def")
        signature = UNSIGNED_FLOAT_SIGNATURE
        if args[0] == "--wired-unsigned-float":
            name = signature.split()[1]
            qualified = "m_bus_application_layer." + name
            replacement = {qualified: replacement[name].replace("def " + name, "def " + qualified, 1)}
            signature = signature.replace(name, qualified, 1)
        source = link_signatures(source, replacement, (signature,))
    elif wired_bcd:
        source = link_wired_bcd(source, definitions)
    elif real32:
        source = link_real32(source, definitions)
    elif wired_integers:
        source = link_wired_integers(source, definitions)
    else:
        source = link(source, definitions)
    model.write_text(source)
