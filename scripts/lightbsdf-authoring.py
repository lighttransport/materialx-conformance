#!/usr/bin/env python3
"""LightBSDF authoring kit: parameter schema, presets, and an OpenPBR converter.

  lightbsdf-authoring.py schema            print the JSON schema of a material
  lightbsdf-authoring.py presets           print the presets
  lightbsdf-authoring.py check FILE        check materials (a JSON object name -> parameters)
  lightbsdf-authoring.py convert FILE      OpenPBR parameters (JSON) -> LightBSDF, with notes
  lightbsdf-authoring.py mtlx FILE         materials (JSON) -> a MaterialX document on stdout

The model clamps every input, so `check` reports out-of-range values as warnings: they are
valid, but the clamped value is what renders.
"""
import json
import sys

# name: (type, default, lo, hi, one-line meaning)
PARAMS = {
    "base_weight": ("float", 1.0, 0, 1, "scale of the diffuse albedo"),
    "base_color": ("color3", [0.8, 0.8, 0.8], 0, 1,
                   "diffuse albedo of a dielectric; reflectance at normal incidence of a metal"),
    "base_metalness": ("float", 0.0, 0, 1, "0 dielectric, 1 metal"),
    "specular_weight": ("float", 1.0, 0, 1, "scale of the dielectric highlight"),
    "specular_roughness": ("float", 0.3, 0, 1, "0 mirror-like, 1 fully rough"),
    "specular_ior": ("float", 1.5, 1.05, 3, "index of refraction (water 1.33, skin 1.4, glass 1.5)"),
    "transmission_weight": ("float", 0.0, 0, 1, "0 opaque, 1 refractive"),
    "transmission_color": ("color3", [1, 1, 1], 0, 1, "tint of transmitted light"),
    "transmission_depth": ("float", 0.0, 0, None,
                           "distance at which the tint is reached; 0 tints at the surface"),
    "subsurface_weight": ("float", 0.0, 0, 1, "0 diffuse, 1 subsurface"),
    "subsurface_color": ("color3", [0.8, 0.8, 0.8], 0, 1, "albedo of the subsurface lobe"),
    "subsurface_radius": ("color3", [1, 1, 1], 0, None, "mean free path per channel, scene units"),
    "coat_weight": ("float", 0.0, 0, 1, "presence of a clear coat"),
    "coat_color": ("color3", [1, 1, 1], 0, 1, "tint of light passing through the coat"),
    "coat_roughness": ("float", 0.0, 0, 1, "roughness of the coat"),
    "coat_ior": ("float", 1.6, 1.05, 3, "index of refraction of the coat"),
    "emission_luminance": ("float", 0.0, 0, None, "emitted luminance"),
    "emission_color": ("color3", [1, 1, 1], 0, 1, "emission colour"),
    "geometry_opacity": ("float", 1.0, 0, 1, "cutout opacity"),
    "geometry_thin_walled": ("boolean", False, None, None,
                             "thin sheet (leaf, paper, open scanned shell): light is not bent"),
}

PRESETS = {
    "skin": {"base_color": [0.80, 0.56, 0.45], "specular_roughness": 0.45, "specular_ior": 1.4,
             "subsurface_weight": 1.0, "subsurface_color": [0.80, 0.56, 0.45],
             "subsurface_radius": [1.0, 0.35, 0.2]},
    "glass": {"transmission_weight": 1.0, "specular_roughness": 0.0, "specular_ior": 1.5},
    "water": {"transmission_weight": 1.0, "specular_roughness": 0.0, "specular_ior": 1.33},
    "gold": {"base_metalness": 1.0, "base_color": [1.0, 0.77, 0.34], "specular_roughness": 0.2},
    "brushed_aluminium": {"base_metalness": 1.0, "base_color": [0.91, 0.92, 0.92],
                          "specular_roughness": 0.5},
    "car_paint": {"base_color": [0.55, 0.02, 0.03], "specular_roughness": 0.5,
                  "coat_weight": 1.0, "coat_roughness": 0.03},
    "plastic": {"base_color": [0.1, 0.3, 0.7], "specular_roughness": 0.35},
    "ceramic": {"base_color": [0.9, 0.88, 0.82], "specular_roughness": 0.1, "coat_weight": 1.0,
                "coat_roughness": 0.02, "coat_ior": 1.5},
    "leaf": {"base_color": [0.15, 0.35, 0.06], "specular_roughness": 0.4,
             "transmission_weight": 0.3, "transmission_color": [0.4, 0.7, 0.1],
             "geometry_thin_walled": True},
    "cloth": {"base_color": [0.4, 0.1, 0.12], "specular_roughness": 0.9, "specular_weight": 0.3},
    "stone": {"base_color": [0.45, 0.43, 0.40], "specular_roughness": 0.8},
    "wood_varnished": {"base_color": [0.42, 0.26, 0.13], "specular_roughness": 0.6,
                       "coat_weight": 0.8, "coat_roughness": 0.1},
}

# OpenPBR inputs with no LightBSDF counterpart, and what happens to them.
DROPPED = {
    "base_diffuse_roughness": "diffuse is Lambert",
    "specular_color": "ignored; a coloured highlight needs base_metalness",
    "specular_roughness_anisotropy": "isotropic only",
    "transmission_scatter": "no volume scattering in glass",
    "transmission_scatter_anisotropy": "no volume scattering in glass",
    "transmission_dispersion_scale": "no dispersion",
    "transmission_dispersion_abbe_number": "no dispersion",
    "subsurface_scatter_anisotropy": "isotropic subsurface",
    "fuzz_weight": "no fuzz lobe; rough cloth: raise specular_roughness",
    "fuzz_color": "no fuzz lobe", "fuzz_roughness": "no fuzz lobe",
    "coat_roughness_anisotropy": "isotropic only", "coat_darkening": "no coat darkening",
    "thin_film_weight": "no thin film", "thin_film_thickness": "no thin film",
    "thin_film_ior": "no thin film",
}


def schema():
    props = {}
    for name, (typ, default, lo, hi, doc) in PARAMS.items():
        if typ == "boolean":
            p = {"type": "boolean"}
        else:
            num = {"type": "number"}
            if lo is not None:
                num["minimum"] = lo
            if hi is not None:
                num["maximum"] = hi
            p = num if typ == "float" else {"type": "array", "items": num, "minItems": 3,
                                            "maxItems": 3}
        p["default"] = default
        p["description"] = doc
        props[name] = p
    return {"$schema": "https://json-schema.org/draft/2020-12/schema",
            "title": "lightbsdf_surface material", "type": "object",
            "properties": props, "additionalProperties": False}


def check(materials):
    errors, warnings = [], []
    for mat, params in materials.items():
        for name, value in params.items():
            if name not in PARAMS:
                errors.append(f"{mat}: unknown parameter {name}")
                continue
            typ, _, lo, hi, _ = PARAMS[name]
            if typ == "boolean":
                if not isinstance(value, bool):
                    errors.append(f"{mat}.{name}: expected a boolean")
                continue
            values = [value] if typ == "float" else value
            if (typ == "color3") != isinstance(value, list) or (typ == "color3" and len(value) != 3):
                errors.append(f"{mat}.{name}: expected {typ}")
                continue
            for v in values:
                if not isinstance(v, (int, float)) or isinstance(v, bool):
                    errors.append(f"{mat}.{name}: expected a number")
                elif (lo is not None and v < lo) or (hi is not None and v > hi):
                    warnings.append(f"{mat}.{name}: {v} is outside [{lo}, {hi}] and will be clamped")
    return errors, warnings


def convert(openpbr):
    out, notes = {}, []
    for name, value in openpbr.items():
        if name in PARAMS:
            out[name] = value
        elif name == "subsurface_radius_scale":
            continue
        elif name in DROPPED:
            default = 0 if name.endswith(("weight", "anisotropy", "scale", "darkening")) else None
            neutral = value == default or value in ([1, 1, 1], [1.0, 1.0, 1.0])
            if not neutral:
                notes.append(f"{name} dropped: {DROPPED[name]}")
        elif name.startswith(("geometry_", "emission_")):
            notes.append(f"{name} dropped: not a LightBSDF input")
        else:
            notes.append(f"{name} dropped: unknown input")
    if "subsurface_radius" in openpbr or "subsurface_radius_scale" in openpbr:
        r = openpbr.get("subsurface_radius", 1.0)
        s = openpbr.get("subsurface_radius_scale", [1.0, 0.5, 0.25])
        r = r if isinstance(r, list) else [r] * 3
        out["subsurface_radius"] = [a * b for a, b in zip(r, s)]
    if openpbr.get("fuzz_weight", 0) > 0 and "specular_roughness" in out:
        notes.append("fuzz present: consider specular_roughness >= 0.8 for a cloth-like look")
    return out, notes


def to_mtlx(materials):
    def fmt(v):
        if isinstance(v, bool):
            return "true" if v else "false"
        return ", ".join(repr(float(x)) for x in v) if isinstance(v, list) else repr(float(v))
    lines = ['<?xml version="1.0"?>', '<materialx version="1.39">']
    for mat, params in materials.items():
        lines.append(f'  <lightbsdf_surface name="{mat}_shader" type="surfaceshader">')
        for name, value in params.items():
            lines.append(f'    <input name="{name}" type="{PARAMS[name][0]}" value="{fmt(value)}" />')
        lines += ['  </lightbsdf_surface>',
                  f'  <surfacematerial name="{mat}" type="material">',
                  f'    <input name="surfaceshader" type="surfaceshader" nodename="{mat}_shader" />',
                  '  </surfacematerial>']
    return "\n".join(lines + ["</materialx>"]) + "\n"


def main(argv):
    if len(argv) < 2 or argv[1] not in ("schema", "presets", "check", "convert", "mtlx"):
        print(__doc__)
        return 2
    cmd = argv[1]
    if cmd == "schema":
        print(json.dumps(schema(), indent=2))
        return 0
    if cmd == "presets":
        print(json.dumps(PRESETS, indent=2))
        return 0
    data = PRESETS if len(argv) < 3 else json.load(open(argv[2]))
    if cmd == "convert":
        out, notes = convert(data)
        print(json.dumps(out, indent=2))
        for n in notes:
            print("note:", n, file=sys.stderr)
        return 0
    errors, warnings = check(data)
    for w in warnings:
        print("warning:", w, file=sys.stderr)
    for e in errors:
        print("error:", e, file=sys.stderr)
    if errors:
        return 1
    if cmd == "mtlx":
        sys.stdout.write(to_mtlx(data))
    else:
        print(f"{len(data)} materials OK, {len(warnings)} warnings")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
