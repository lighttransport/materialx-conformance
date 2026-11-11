#!/usr/bin/env python3
"""Check the scalar-mix and layer structure of the vendored OpenPBR graph."""
import argparse
import sys
import xml.etree.ElementTree as ET
from pathlib import Path


def fail(message: str) -> None:
    raise SystemExit(f"OpenPBR structure: {message}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--graph", type=Path, required=True)
    args = parser.parse_args()
    try:
        root = ET.parse(args.graph).getroot()
    except (OSError, ET.ParseError) as exc:
        fail(f"cannot parse {args.graph}: {exc}")

    definitions = {elem.get("name"): elem for elem in root.findall("nodedef")}
    definition = definitions.get("ND_open_pbr_surface_surfaceshader")
    if definition is None or definition.get("version") != "1.1.2":
        fail("missing OpenPBR Surface 1.1.2 nodedef")
    graph = next((e for e in root.findall("nodegraph")
                  if e.get("name") == "NG_open_pbr_surface_surfaceshader"), None)
    if graph is None:
        fail("missing OpenPBR Surface nodegraph")

    nodes = {e.get("name"): e for e in graph if e.get("name")}

    def node(name: str, category: str | None = None) -> ET.Element:
        result = nodes.get(name)
        if result is None:
            fail(f"missing node {name}")
        if category is not None and result.tag != category:
            fail(f"{name} has category {result.tag}, expected {category}")
        return result

    def port(node_name: str, input_name: str) -> ET.Element:
        result = node(node_name).find(f"input[@name='{input_name}']")
        if result is None:
            fail(f"{node_name} is missing input {input_name}")
        return result

    def binding(node_name: str, input_name: str, attribute: str,
                expected: str) -> None:
        actual = port(node_name, input_name).get(attribute)
        if actual != expected:
            fail(f"{node_name}.{input_name} {attribute}={actual!r}, expected {expected!r}")

    # The thin-walled subsurface mix gives reflection q=(1+a)/2 and transmission 1-q.
    node("subsurface_thin_walled", "mix")
    binding("subsurface_thin_walled", "fg", "nodename",
            "subsurface_thin_walled_transmission_bsdf")
    binding("subsurface_thin_walled", "bg", "nodename",
            "subsurface_thin_walled_reflection_bsdf")
    binding("subsurface_thin_walled", "mix", "nodename",
            "subsurface_thin_walled_mix")
    node("subsurface_thin_walled_mix", "add")
    binding("subsurface_thin_walled_mix", "in1", "value", "0.5")
    binding("subsurface_thin_walled_mix", "in2", "nodename",
            "subsurface_scatter_anisotropy_half")
    node("subsurface_scatter_anisotropy_half", "multiply")
    binding("subsurface_scatter_anisotropy_half", "in1", "interfacename",
            "subsurface_scatter_anisotropy")
    binding("subsurface_scatter_anisotropy_half", "in2", "value", "0.5")

    # Follow the nested mix order that determines the selected base-lobe weights.
    node("opaque_base", "mix")
    binding("opaque_base", "fg", "nodename", "selected_subsurface")
    binding("opaque_base", "bg", "nodename", "diffuse_bsdf")
    binding("opaque_base", "mix", "interfacename", "subsurface_weight")
    node("dielectric_substrate", "mix")
    binding("dielectric_substrate", "fg", "nodename",
            "dielectric_volume_transmission")
    binding("dielectric_substrate", "bg", "nodename", "opaque_base")
    binding("dielectric_substrate", "mix", "interfacename",
            "transmission_weight")
    node("base_substrate", "mix")
    binding("base_substrate", "fg", "nodename", "metal_bsdf_tf_mix")
    binding("base_substrate", "bg", "nodename", "dielectric_base")
    binding("base_substrate", "mix", "interfacename", "base_metalness")

    # Verify the output keeps coat and fuzz as ordered vertical layers.
    node("coat_layer", "layer")
    binding("coat_layer", "top", "nodename", "coat_bsdf")
    node("fuzz_layer", "layer")
    binding("fuzz_layer", "top", "nodename", "fuzz_bsdf")
    binding("fuzz_layer", "base", "nodename", "coat_layer")
    binding("shader_constructor", "bsdf", "nodename", "fuzz_layer")
    print("OpenPBR structure: 1.1.2 mixture and layer checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
