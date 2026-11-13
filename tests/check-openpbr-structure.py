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

    # Coat-dependent roughness and the TIR-safe relative IOR used by the
    # OpenPBR base dielectric. Check categories as well as every source port.
    remap_nodes = {
        "coat_roughness_to_power_4": "power",
        "two_times_coat_roughness_to_power_4": "multiply",
        "specular_roughness_to_power_4": "power",
        "add_coat_and_spec_roughnesses_to_power_4": "add",
        "min_1_add_coat_and_spec_roughnesses_to_power_4": "min",
        "coat_affected_specular_roughness": "power",
        "effective_specular_roughness": "mix",
        "specular_to_coat_ior_ratio": "divide",
        "coat_to_specular_ior_ratio": "divide",
        "specular_to_coat_ior_ratio_tir_fix": "ifgreater",
        "eta_s": "mix",
    }
    for name, category in remap_nodes.items():
        node(name, category)
    remap_ports = [
        ("coat_roughness_to_power_4", "in1", "interfacename", "coat_roughness"),
        ("coat_roughness_to_power_4", "in2", "value", "4.0"),
        ("two_times_coat_roughness_to_power_4", "in1", "nodename", "coat_roughness_to_power_4"),
        ("two_times_coat_roughness_to_power_4", "in2", "value", "2.0"),
        ("specular_roughness_to_power_4", "in1", "interfacename", "specular_roughness"),
        ("specular_roughness_to_power_4", "in2", "value", "4.0"),
        ("add_coat_and_spec_roughnesses_to_power_4", "in1", "nodename", "two_times_coat_roughness_to_power_4"),
        ("add_coat_and_spec_roughnesses_to_power_4", "in2", "nodename", "specular_roughness_to_power_4"),
        ("min_1_add_coat_and_spec_roughnesses_to_power_4", "in1", "value", "1.0"),
        ("min_1_add_coat_and_spec_roughnesses_to_power_4", "in2", "nodename", "add_coat_and_spec_roughnesses_to_power_4"),
        ("coat_affected_specular_roughness", "in1", "nodename", "min_1_add_coat_and_spec_roughnesses_to_power_4"),
        ("coat_affected_specular_roughness", "in2", "value", "0.25"),
        ("effective_specular_roughness", "fg", "nodename", "coat_affected_specular_roughness"),
        ("effective_specular_roughness", "bg", "interfacename", "specular_roughness"),
        ("effective_specular_roughness", "mix", "interfacename", "coat_weight"),
        ("specular_to_coat_ior_ratio", "in1", "interfacename", "specular_ior"),
        ("specular_to_coat_ior_ratio", "in2", "interfacename", "coat_ior"),
        ("coat_to_specular_ior_ratio", "in1", "interfacename", "coat_ior"),
        ("coat_to_specular_ior_ratio", "in2", "interfacename", "specular_ior"),
        ("specular_to_coat_ior_ratio_tir_fix", "value1", "nodename", "specular_to_coat_ior_ratio"),
        ("specular_to_coat_ior_ratio_tir_fix", "value2", "value", "1.0"),
        ("specular_to_coat_ior_ratio_tir_fix", "in1", "nodename", "specular_to_coat_ior_ratio"),
        ("specular_to_coat_ior_ratio_tir_fix", "in2", "nodename", "coat_to_specular_ior_ratio"),
        ("eta_s", "fg", "nodename", "specular_to_coat_ior_ratio_tir_fix"),
        ("eta_s", "bg", "interfacename", "specular_ior"),
        ("eta_s", "mix", "interfacename", "coat_weight"),
    ]
    for name, input_name, attribute, expected in remap_ports:
        binding(name, input_name, attribute, expected)

    # Both dielectric closures use the same specular-weighted interface IOR.
    node("modulated_eta_s", "divide")
    node("dielectric_reflection", "dielectric_bsdf")
    node("dielectric_transmission", "dielectric_bsdf")
    binding("dielectric_reflection", "ior", "nodename", "modulated_eta_s")
    binding("dielectric_reflection", "scatter_mode", "value", "R")
    binding("dielectric_transmission", "ior", "nodename", "modulated_eta_s")
    binding("dielectric_transmission", "scatter_mode", "value", "T")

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
    # Check the graph-derived coat F0, Kcoat, albedo estimates, and attenuations.
    node("coat_ior_minus_one", "subtract")
    binding("coat_ior_minus_one", "in1", "interfacename", "coat_ior")
    binding("coat_ior_minus_one", "in2", "value", "1.0")
    node("coat_ior_plus_one", "add")
    binding("coat_ior_plus_one", "in1", "value", "1.0")
    binding("coat_ior_plus_one", "in2", "interfacename", "coat_ior")
    node("coat_ior_to_F0_sqrt", "divide")
    binding("coat_ior_to_F0_sqrt", "in1", "nodename", "coat_ior_minus_one")
    binding("coat_ior_to_F0_sqrt", "in2", "nodename", "coat_ior_plus_one")
    node("coat_ior_to_F0", "multiply")
    binding("coat_ior_to_F0", "in1", "nodename", "coat_ior_to_F0_sqrt")
    binding("coat_ior_to_F0", "in2", "nodename", "coat_ior_to_F0_sqrt")

    node("one_minus_coat_F0", "subtract")
    binding("one_minus_coat_F0", "in1", "value", "1.0")
    binding("one_minus_coat_F0", "in2", "nodename", "coat_ior_to_F0")
    node("coat_ior_sqr", "multiply")
    binding("coat_ior_sqr", "in1", "interfacename", "coat_ior")
    binding("coat_ior_sqr", "in2", "interfacename", "coat_ior")
    node("one_minus_coat_F0_over_eta2", "divide")
    binding("one_minus_coat_F0_over_eta2", "in1", "nodename", "one_minus_coat_F0")
    binding("one_minus_coat_F0_over_eta2", "in2", "nodename", "coat_ior_sqr")
    node("Kcoat", "subtract")
    binding("Kcoat", "in1", "value", "1.0")
    binding("Kcoat", "in2", "nodename", "one_minus_coat_F0_over_eta2")

    node("Emetal", "multiply")
    binding("Emetal", "in1", "interfacename", "base_color")
    binding("Emetal", "in2", "interfacename", "specular_weight")
    node("Edielectric", "mix")
    binding("Edielectric", "fg", "interfacename", "subsurface_color")
    binding("Edielectric", "bg", "interfacename", "base_color")
    binding("Edielectric", "mix", "interfacename", "subsurface_weight")
    node("Ebase", "mix")
    binding("Ebase", "fg", "nodename", "Emetal")
    binding("Ebase", "bg", "nodename", "Edielectric")
    binding("Ebase", "mix", "interfacename", "base_metalness")
    node("Ebase_Kcoat", "multiply")
    binding("Ebase_Kcoat", "in1", "nodename", "Ebase")
    binding("Ebase_Kcoat", "in2", "nodename", "Kcoat")
    node("one_minus_Ebase_Kcoat", "subtract")
    binding("one_minus_Ebase_Kcoat", "in1", "value", "1.0, 1.0, 1.0")
    binding("one_minus_Ebase_Kcoat", "in2", "nodename", "Ebase_Kcoat")
    node("one_minus_Kcoat_color", "convert")
    binding("one_minus_Kcoat_color", "in", "nodename", "one_minus_Kcoat")
    node("base_darkening", "divide")
    binding("base_darkening", "in1", "nodename", "one_minus_Kcoat_color")
    binding("base_darkening", "in2", "nodename", "one_minus_Ebase_Kcoat")
    node("coat_weight_times_coat_darkening", "multiply")
    binding("coat_weight_times_coat_darkening", "in1", "interfacename", "coat_weight")
    binding("coat_weight_times_coat_darkening", "in2", "interfacename", "coat_darkening")
    node("modulated_base_darkening", "mix")
    binding("modulated_base_darkening", "fg", "nodename", "base_darkening")
    binding("modulated_base_darkening", "bg", "value", "1.0, 1.0, 1.0")
    binding("modulated_base_darkening", "mix", "nodename",
            "coat_weight_times_coat_darkening")
    node("darkened_base_substrate", "multiply")
    binding("darkened_base_substrate", "in1", "nodename", "base_substrate")
    binding("darkened_base_substrate", "in2", "nodename", "modulated_base_darkening")
    node("coat_attenuation", "mix")
    binding("coat_attenuation", "fg", "interfacename", "coat_color")
    binding("coat_attenuation", "bg", "value", "1.0, 1.0, 1.0")
    binding("coat_attenuation", "mix", "interfacename", "coat_weight")
    node("coat_substrate_attenuated", "multiply")
    binding("coat_substrate_attenuated", "in1", "nodename", "darkened_base_substrate")
    binding("coat_substrate_attenuated", "in2", "nodename", "coat_attenuation")
    binding("coat_layer", "base", "nodename", "coat_substrate_attenuated")

    node("fuzz_bsdf", "sheen_bsdf")
    for input_name in ("weight", "color", "roughness"):
        binding("fuzz_bsdf", input_name, "interfacename", "fuzz_" + input_name)
    binding("fuzz_bsdf", "mode", "value", "zeltner")
    node("fuzz_layer", "layer")
    binding("fuzz_layer", "top", "nodename", "fuzz_bsdf")
    binding("fuzz_layer", "base", "nodename", "coat_layer")

    print("OpenPBR structure: 1.1.2 mix, coat formula, and layer checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
