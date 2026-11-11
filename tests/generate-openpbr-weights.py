#!/usr/bin/env python3
"""Generate/check exact OpenPBR lobe-weight vectors from the ten examples."""
import argparse
import json
import sys
import xml.etree.ElementTree as ET
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path

EXAMPLES = {
    "open_pbr_aluminum_brushed",
    "open_pbr_carpaint",
    "open_pbr_default",
    "open_pbr_glass",
    "open_pbr_honey",
    "open_pbr_ketchup",
    "open_pbr_lightbulb",
    "open_pbr_pearl",
    "open_pbr_soapbubble",
    "open_pbr_velvet",
}
FLOAT_INPUTS = (
    "base_weight",
    "subsurface_weight",
    "transmission_weight",
    "base_metalness",
    "subsurface_scatter_anisotropy",
)


def fail(message):
    raise SystemExit(f"OpenPBR vectors: {message}")


def read_root(path):
    try:
        return ET.parse(path).getroot()
    except (OSError, ET.ParseError) as exc:
        fail(f"cannot parse {path}: {exc}")


def fraction(text, context):
    try:
        return Fraction(Decimal(text))
    except (InvalidOperation, ValueError, ZeroDivisionError):
        fail(f"{context} is not a decimal number: {text!r}")


def rational(value):
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def authored_inputs(node):
    result = {}
    for child in node.findall("input"):
        name = child.get("name")
        if name:
            if child.get("value") is not None:
                result[name] = child.get("value")
            elif child.get("nodename") or child.get("nodegraph") or child.get("interfacename"):
                fail(f"example input {name} is connected; expected literal material controls")
    return result


def build_vectors(materials_dir, library_path):
    library = read_root(library_path)
    nodedef = next((e for e in library.findall("nodedef")
                    if e.get("node") == "open_pbr_surface" and
                    e.get("isdefaultversion") == "true"), None)
    if nodedef is None or nodedef.get("version") != "1.1.2":
        fail("expected the OpenPBR Surface 1.1.2 default nodedef")
    defaults = {}
    for item in nodedef.findall("input"):
        if item.get("name") in FLOAT_INPUTS or item.get("name") == "geometry_thin_walled":
            if item.get("value") is not None:
                defaults[item.get("name")] = item.get("value")
    missing = (set(FLOAT_INPUTS) | {"geometry_thin_walled"}) - defaults.keys()
    if missing:
        fail(f"nodedef is missing defaults for {sorted(missing)}")

    files = {p.stem: p for p in materials_dir.glob("*.mtlx")}
    if set(files) != EXAMPLES:
        fail(f"expected exactly the ten OpenPBR examples; got {sorted(files)}")
    vectors = []
    for name in sorted(EXAMPLES):
        root = read_root(files[name])
        node = next((e for e in root.iter()
                     if e.tag == "open_pbr_surface" and e.get("name") ==
                     "open_pbr_surface_surfaceshader"), None)
        if node is None:
            fail(f"{files[name]} has no OpenPBR Surface node instance")
        values = dict(defaults)
        values.update(authored_inputs(node))
        inputs = {}
        for key in FLOAT_INPUTS:
            inputs[key] = fraction(values[key], f"{name}.{key}")
        thin_value = values["geometry_thin_walled"].strip().lower()
        if thin_value not in {"true", "false"}:
            fail(f"{name}.geometry_thin_walled is not boolean: {thin_value!r}")
        thin_walled = thin_value == "true"

        base = inputs["base_weight"]
        subsurface = inputs["subsurface_weight"]
        transmission = inputs["transmission_weight"]
        metalness = inputs["base_metalness"]
        anisotropy = inputs["subsurface_scatter_anisotropy"]
        thin_reflection = (1 + anisotropy) / 2
        thin_transmission = 1 - thin_reflection
        selected_subsurface = (1 - transmission) * subsurface
        weights = {
            "diffuse": (1 - transmission) * (1 - subsurface) * base,
            "subsurface_volume": selected_subsurface if not thin_walled else Fraction(0),
            "subsurface_thinwall_reflection": selected_subsurface * thin_reflection if thin_walled else Fraction(0),
            "subsurface_thinwall_transmission": selected_subsurface * thin_transmission if thin_walled else Fraction(0),
            "transmission": transmission,
            "metal_selection": metalness,
            "dielectric_selection": 1 - metalness,
        }
        unit = Fraction(1)
        for key, value in inputs.items():
            if key in {"subsurface_scatter_anisotropy"}:
                if not -unit <= value <= unit:
                    fail(f"{name}.{key} is outside [-1, 1]")
            elif not 0 <= value <= unit:
                fail(f"{name}.{key} is outside [0, 1]")
        if sum(weights[key] for key in ("diffuse", "subsurface_volume",
                                        "subsurface_thinwall_reflection",
                                        "subsurface_thinwall_transmission",
                                        "transmission")) > unit:
            fail(f"{name} base mixture weights exceed one")
        if weights["metal_selection"] + weights["dielectric_selection"] != unit:
            fail(f"{name} metal/dielectric weights do not partition unity")
        vectors.append({
            "material": name,
            "inputs": {**{k: rational(v) for k, v in inputs.items()},
                       "geometry_thin_walled": thin_walled},
            "weights": {k: rational(v) for k, v in weights.items()},
        })
    return {"schema": "openpbr-weights-1.1.2", "vectors": vectors}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--materials", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = build_vectors(args.materials, args.library)
    text = json.dumps(expected, indent=2, sort_keys=True) + "\n"
    if args.check:
        try:
            existing = args.out.read_text()
        except OSError as exc:
            fail(f"cannot read {args.out}: {exc}")
        if existing != text:
            fail(f"{args.out} is stale; regenerate with this command without --check")
        print(f"OpenPBR vectors: {len(expected['vectors'])} exact material cases agree")
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
        print(f"wrote {len(expected['vectors'])} OpenPBR vectors to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
