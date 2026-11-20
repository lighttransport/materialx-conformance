#!/usr/bin/env python3
"""White-furnace energy sweep for OpenPBR across renderers.

Columns: `cpu` (LightRT mtlxrender, the verified CPU BSDF), `rt` (LightUSD
lusdview Vulkan path tracer) and `hip` (LightUSD lusdview HIP path tracer). A
unit sphere under a uniform white environment must not exceed 1 (mean within
3 standard errors); the background must read 1. The per-material means also
expose parity gaps between renderers (report in furnace-report.json).

Needs oiiotool (OpenImageIO) to write the white environment and read EXRs.
Exits 77 when a requested renderer or oiiotool is missing.
"""
import argparse, json, math, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import exrstats

MATERIALS = {
    "diffuse": {"base_color": (1, 1, 1), "specular_weight": 0},
    "metal_r03": {"base_color": (1, 1, 1), "base_metalness": 1, "specular_roughness": 0.3},
    "metal_r08": {"base_color": (1, 1, 1), "base_metalness": 1, "specular_roughness": 0.8},
    "dielectric_r04": {"base_color": (1, 1, 1), "specular_weight": 1, "specular_roughness": 0.4},
    "glass_r0": {"transmission_weight": 1, "specular_roughness": 0},
    "glass_r03": {"transmission_weight": 1, "specular_roughness": 0.3},
    "glass_r03_nospec": {"transmission_weight": 1, "specular_roughness": 0.3, "specular_weight": 0},
    "glass_r03_ior1": {"transmission_weight": 1, "specular_roughness": 0.3, "specular_ior": 1.0},
    "coat": {"base_color": (1, 1, 1), "coat_weight": 1, "coat_roughness": 0.2},
    "coat_gray": {"base_color": (0.5, 0.5, 0.5), "coat_weight": 1, "coat_roughness": 0.2},
    "coat_gray_nodark": {"base_color": (0.5, 0.5, 0.5), "coat_weight": 1, "coat_roughness": 0.2,
                         "coat_darkening": 0},
    "fuzz": {"base_color": (1, 1, 1), "fuzz_weight": 1, "fuzz_roughness": 0.5},
    "film_metal": {"base_color": (1, 1, 1), "base_metalness": 1, "specular_roughness": 0.2,
                   "thin_film_weight": 1, "thin_film_thickness": 0.5},
}
TYPES = {"base_color": "color3f"}


# Known energy-creation failures, kept as explicit expected failures instead of weakening the gate.  An entry that
# starts to pass fails the sweep ("unexpected pass") so it is removed and cannot linger.
KNOWN_FAIL = {
    ("glass_r03", "rt"): "Vulkan rough glass: smooth refraction weight (1 - F(nv)) next to a rough reflection lobe "
                         "(doc/validation/gpu-furnace-2026-11-19.md, rough glass table)",
}


def scene(params):
    lines = []
    for k, v in params.items():
        t = TYPES.get(k, "float")
        val = f"({v[0]}, {v[1]}, {v[2]})" if isinstance(v, tuple) else repr(float(v))
        lines.append(f"                {t} inputs:{k} = {val}")
    return f'''#usda 1.0
(
    upAxis = "Y"
    defaultPrim = "World"
)
def Xform "World" {{
    def DomeLight "Dome" {{
        float inputs:intensity = 1
        color3f inputs:color = (1, 1, 1)
    }}
    def Camera "Cam" {{
        float focalLength = 50
        float horizontalAperture = 20
        float verticalAperture = 20
        double3 xformOp:translate = (0, 0, 6)
        uniform token[] xformOpOrder = ["xformOp:translate"]
    }}
    def Sphere "Ball" (prepend apiSchemas = ["MaterialBindingAPI"]) {{
        double radius = 1
        rel material:binding = </World/Looks/M>
    }}
    def Scope "Looks" {{
        def Material "M" {{
            token outputs:mtlx:surface.connect = </World/Looks/M/S.outputs:surface>
            def Shader "S" {{
                uniform token info:id = "ND_open_pbr_surface_surfaceshader"
{chr(10).join(lines)}
                token outputs:surface
            }}
        }}
    }}
}}
'''


MTLX_TYPES = {"base_color": "color3"}


def mtlx(params):
    inputs = []
    for k, v in params.items():
        t = MTLX_TYPES.get(k, "float")
        val = ", ".join(str(float(x)) for x in v) if isinstance(v, tuple) else str(float(v))
        inputs.append(f'    <input name="{k}" type="{t}" value="{val}" />')
    return ('<?xml version="1.0"?>\n<materialx version="1.39">\n'
            '  <open_pbr_surface name="S" type="surfaceshader">\n' + "\n".join(inputs) +
            '\n  </open_pbr_surface>\n  <surfacematerial name="M" type="material">\n'
            '    <input name="surfaceshader" type="surfaceshader" nodename="S" />\n'
            '  </surfacematerial>\n</materialx>\n')


def write_sphere(path, n=96, m=48):
    verts, faces = [], []
    for i in range(m + 1):
        th = math.pi * i / m
        for j in range(n + 1):
            ph = 2 * math.pi * j / n
            verts.append((math.sin(th) * math.cos(ph), math.cos(th), math.sin(th) * math.sin(ph)))
    for i in range(m):
        for j in range(n):
            a = i * (n + 1) + j + 1
            b = a + n + 1
            faces += [(a, b + 1, b), (a, a + 1, b + 1)]
    with open(path, "w") as f:
        f.write("".join(f"v {x:.7f} {y:.7f} {z:.7f}\n" for x, y, z in verts))
        f.write("".join(f"vn {x:.7f} {y:.7f} {z:.7f}\n" for x, y, z in verts))
        f.write("".join(f"f {a}//{a} {b}//{b} {c}//{c}\n" for a, b, c in faces))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lusdview", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--samples", type=int, default=1024)
    ap.add_argument("--backends", default="cpu,rt,hip")
    ap.add_argument("--only", default="", help="comma-separated material subset")
    ap.add_argument("--mtlxrender", default="/mnt/nvme02/work/lightrt-mtlx/examples/mtlxrender/mtlxrender")
    args = ap.parse_args()
    out = Path(args.out); out.mkdir(parents=True, exist_ok=True)
    import shutil
    if not shutil.which(exrstats.OIIO) and not Path(exrstats.OIIO).exists():
        print("SKIP: oiiotool unavailable"); sys.exit(77)
    write_sphere(out / "sphere.obj")
    subprocess.run([exrstats.OIIO, "--create", "64x32", "3", "--fill:color=1,1,1", "0,0,64,32",
                    "-d", "float", "-o", str(out / "white.exr")], check=True, env=exrstats.ENV,
                   capture_output=True)
    results, failures = [], []
    for name, params in MATERIALS.items():
        if args.only and name not in args.only.split(","):
            continue
        usda = out / f"{name}.usda"
        usda.write_text(scene(params))
        for be in args.backends.split(","):
            exr = out / f"{name}.{be}.exr"
            flags = ["--rt"] if be == "rt" else ["--hip"]
            here = out
            if be == "cpu":
                (out / f"{name}.mtlx").write_text(mtlx(params))
                fov = 2 * math.degrees(math.atan(10 / 50))
                cmd = [args.mtlxrender, "--obj", str(here / "sphere.obj"), "--mtlx",
                       str(out / f"{name}.mtlx"), "--env", str(here / "white.exr"),
                       "--w", "96", "--h", "96", "--spp", str(args.samples), "--bounces", "12",
                       "--cam-eye", "0,0,6", "--cam-target", "0,0,0", "--cam-fov", f"{fov:.6f}",
                       "--out", str(exr)]
            else:
              cmd = ["xvfb-run", "-a", args.lusdview, *flags, "--path-trace", "--pt-quality", "final",
                   "--frames", str(args.samples), "--pt-samples", str(args.samples),
                   "--pt-variance", "0", "--pt-firefly-clamp", "0", "--pt-denoise", "off",
                   "--size", "96x96", "--camera", "/World/Cam",
                   "--linear-output", str(exr), "--screenshot", str(out / f"{name}.{be}.png"),
                   str(usda)]
            if not Path(cmd[0] if be == "cpu" else args.lusdview).exists():
                print(f"SKIP: renderer for {be} unavailable"); sys.exit(77)
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800)
            if be == "hip" and "HIP" not in r.stdout + r.stderr:
                print("SKIP: no HIP device"); sys.exit(77)
            if r.returncode != 0 or not exr.exists():
                failures.append(f"{name}/{be}: render failed: {r.stdout[-300:]}{r.stderr[-300:]}")
                continue
            img = exrstats.load(str(exr))
            h, w, _ = img.shape
            region = img[h//2 - h//6:h//2 + h//6, w//2 - w//6:w//2 + w//6].mean(axis=2)
            mean = float(region.mean()); sem = float(region.std() / math.sqrt(region.size))
            bg = float(img[1:4, 1:4].mean())
            ok = mean <= 1.0 + max(3 * sem, 0.005) and abs(bg - 1) < 1e-3
            results.append({"material": name, "backend": be, "mean": mean, "sem": sem,
                            "background": bg, "pass": ok})
            print(f"{name:16s} {be:4s} mean {mean:.4f} +- {sem:.4f} bg {bg:.4f} {'PASS' if ok else 'FAIL'}",
                  flush=True)
            known = KNOWN_FAIL.get((name, be))
            if not ok and known:
                print(f"  known failure (expected): {known}")
            elif not ok:
                failures.append(f"{name}/{be}: mean {mean:.4f} > 1 + 3 sem ({sem:.4f}) or bg {bg}")
            elif known:
                failures.append(f"{name}/{be}: unexpected pass of a known failure; remove it from KNOWN_FAIL ({known})")
    (out / "furnace-report.json").write_text(json.dumps(results, indent=1))
    if failures:
        print("\n".join(failures)); sys.exit(1)


if __name__ == "__main__":
    main()
