# GPU white-furnace energy sweep — 2026-11-19

Open item 5 ("GPU shaders are not covered by the energy sweeps") is now covered on this
host (AMD Radeon RX 9070 XT). `tests/gpu-furnace/furnace_sweep.py` renders a unit sphere
under a uniform white environment with nine OpenPBR configurations and compares three
implementations:

- `cpu`: LightRT `mtlxrender`, the verified CPU BSDF (`bsdf.c`), 1024 spp;
- `rt`: LightUSD `lusdview --rt --path-trace` (Vulkan; this device uses the compute-BVH
  shader `raytrace_swbvh.comp`), 512 spp;
- `hip`: LightUSD `lusdview --hip --path-trace` (shared CUDA/HIP kernel), 512 spp.

The gate is passivity: the sphere's center mean must be at most 1 + max(3 SEM, 0.005), and the
background must equal 1. Every case passes. The means also expose renderer parity gaps.

| material | CPU (LightRT bsdf.c) | VK RT | HIP |
|---|---|---|---|
| `diffuse` | 0.9988 ± 0.0003 | 1.0002 ± 0.0004 | 1.0009 ± 0.0006 |
| `metal_r03` | 0.9899 ± 0.0003 | 0.9860 ± 0.0004 | 0.9859 ± 0.0005 |
| `metal_r08` | 0.9967 ± 0.0006 | 0.5690 ± 0.0007 | 0.5686 ± 0.0007 |
| `dielectric_r04` | 0.9998 ± 0.0003 | 0.9978 ± 0.0005 | 0.9980 ± 0.0005 |
| `glass_r0` | 0.9998 ± 0.0002 | 0.9829 ± 0.0012 | 0.9852 ± 0.0008 |
| `glass_r03` | 0.9846 ± 0.0010 | 0.9943 ± 0.0013 | 0.9798 ± 0.0010 |
| `coat` | 0.9986 ± 0.0005 | 0.9994 ± 0.0005 | 0.9999 ± 0.0004 |
| `fuzz` | 0.9990 ± 0.0003 | 1.0010 ± 0.0005 | 1.0018 ± 0.0005 |
| `film_metal` | 0.5097 ± 0.0004 | 0.9972 ± 0.0003 | 0.9976 ± 0.0003 |

## Findings

1. **HIP coat darkening (fixed, LightUSD `e621223a6`).** The white coated diffuse returned
   0.817 on HIP. The CUDA/HIP kernel scaled the base by a fixed `1 - 0.2 coat_darkening`,
   whereas OpenPBR uses the albedo-aware ratio `(1 - Kcoat)/(1 - Ebase Kcoat)`, which
   leaves a white base unchanged. Vulkan read `coat_darkening` from the `thin_walled`
   slot (`.w` instead of `.z`), and the input never crossed tydra or the C render API. All
   GPU path tracers now use the spec ratio. Coat now measures 0.9994 on VK and 0.9999 on HIP.
   A gray base (0.5) with `coat_darkening = 0` measures 0.544 on both backends, against
   0.527 on the CPU reference. With darkening, the GPUs give 0.361 and the CPU 0.309. The
   GPU applies the ratio to the base colour, while the CPU applies it to the whole
   base-layer throughput. This is a remaining parity gap, not a passivity violation.
2. **Thin film on Schlick substrates (upstream, `issues/materialx/04`).** The CPU reference
   halves a white filmed metal to about 0.50 for every film thickness. A film with
   `thin_film_ior = 1`, which is optically absent, gives `0.5 f`. The cause is MaterialX's
   `mx_fresnel_airy`, which ported verbatim halves the substrate reflectance twice. The
   GPU tracers do not halve.
3. **Rough-conductor multiple scattering (fixed, LightUSD GPU compensation commit).** White
   metal at roughness 0.8 measured 0.569 on both GPU backends and 0.997 on the CPU: the GPU
   conductors lacked MaterialX's GGX energy compensation. All GPU path tracers now apply
   `mx_ggx_energy_compensation` to the metallic share of the GGX reflection. After the fix,
   roughness 0.8 gives 0.989 on VK and 0.988 on HIP, and roughness 0.3 gives 0.999. Every
   material stays at or below 1. The table above shows the values from before the fix.
4. **Smaller gaps.** Smooth glass gives 0.983 / 0.985 on the GPUs against 1.000 on the CPU.
   Rough glass gives 0.994 on VK and 0.980 on HIP, against 0.985 on the CPU. HIP fuzz is
   1.0018 ± 0.0005 at 512 spp. At 2048 spp, VK measures 1.0012 ± 0.0003 and HIP
   1.0016 ± 0.0002, against 0.9993 on the CPU. That is a real excess of about 0.15% in the GPU
   fuzz estimator. Both values stay inside the gate; see
   [spec questions](spec-questions-2026-11-19.md) section 7.
