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

Corrected 2026-11-20 (see "Framing artifact" below; 512 spp, `--camera /World/Cam`, LightUSD `65b25d0af` + later):

| material | CPU (LightRT) | VK RT | HIP |
|---|---|---|---|
| `diffuse` | 0.9985 ± 0.0004 | 1.0002 ± 0.0004 | 1.0000 ± 0.0003 |
| `metal_r03` | 0.9898 ± 0.0004 | 0.9899 ± 0.0004 | 0.9902 ± 0.0004 |
| `metal_r08` | 0.9963 ± 0.0009 | 0.9948 ± 0.0009 | 0.9943 ± 0.0009 |
| `dielectric_r04` | 0.9997 ± 0.0004 | 0.9989 ± 0.0004 | 0.9987 ± 0.0004 |
| `glass_r0` | 1.0000 ± 0.0003 | 0.9997 ± 0.0000 | 0.9993 ± 0.0000 |
| `glass_r03` | 0.9853 ± 0.0016 | 1.0136 ± 0.0002 **FAIL** | 0.9960 ± 0.0002 |
| `coat` | 0.9989 ± 0.0007 | 0.9992 ± 0.0004 | 0.9991 ± 0.0004 |
| `coat_gray` | 0.3090 ± 0.0002 | 0.3090 ± 0.0002 | 0.3088 ± 0.0002 |
| `coat_gray_nodark` | 0.5266 ± 0.0004 | 0.5268 ± 0.0002 | 0.5267 ± 0.0002 |
| `fuzz` | 0.9990 ± 0.0004 | 1.0012 ± 0.0004 | 1.0011 ± 0.0004 |
| `film_metal` | 0.5096 ± 0.0004 | 0.9969 ± 0.0003 | 0.9972 ± 0.0003 |

## Findings

0. **Framing artifact (2026-11-20), withdraws the "specular excess" and the coat residual.** The harness's GPU command did not
   select the scene camera, so `lusdview` auto-framed: the sphere had radius 22 px (0.46 of the half-width) against 40 px (0.83)
   in the CPU render. The "central third" region of the GPU image therefore sampled incidence angles up to 47° (and reached the
   limb), where the Fresnel grazing term legitimately grows, against 24° on the CPU. Evidence: removing the grazing term in the
   HIP kernel made a black metal read `0.0010` (the CPU value) instead of `0.0070`; with `--camera /World/Cam` the unmodified
   renderer reads `0.0011` (black metal), `0.0400` (dielectric, CPU `0.0403`), `coat_gray` `0.3090` / `0.3088` (CPU `0.3090`) and
   `coat_gray_nodark` `0.5268` / `0.5267` (CPU `0.5266`). The harness now passes `--camera /World/Cam`. The statements below about a
   remaining 0.006 residual, an `(F90 - F0)` excess and a `0.5029` diffuse reading are **withdrawn** as measurements of the wrong
   incidence angles; the F90 = specular-weight fix (`1efb0b6ad`) is still correct (LightRT also uses `F90 = specular weight`).
   New: rough glass (corrected sweep, 512 spp, `transmission_weight = 1`):

   | roughness | CPU | VK RT | HIP |
   |---|---|---|---|
   | 0.05 / 0.1 | 0.999 / 0.999 | 1.0013 (r 0.1) | 0.999 / 0.999 |
   | 0.2 | 0.9959 | **1.0066 FAIL** | 0.9985 |
   | 0.3 | 0.9853 | **1.0136 FAIL** | 0.9960 |
   | 0.5 | 0.8927 | **1.0138 FAIL** | 0.9819 |
   | 0.7 | 0.6860 | 0.9875 | 0.9615 |
   | 1.0 | 0.3736 | 0.9491 | 0.9374 |

   The CPU is single-scatter GGX (energy falls with roughness). Both GPU tracers transmit with a *smooth* refraction
   (`refract(rd, n, eta)`, weight `transmissionCoefficient / probability`, `raytrace.comp`) and only the reflection lobe is
   rough, so rough glass on the GPU is "smooth transmission + rough reflection". The rough-reflection Fresnel average
   `E[F(vh)]` rises with roughness while the transmission weight keeps the smooth `(1 - F(nv))`, so the sum can exceed 1
   (VK, `r = 0.2 .. 0.5`). This is a GPU modelling gap (no rough BTDF), not a harness effect. Not fixed; a fix needs the rough
   transmission lobe or an energy-conserving rescale of the transmission weight by `1 - E[F(vh)]`.

1. **HIP coat darkening (fixed, LightUSD `e621223a6`).** The white coated diffuse returned
   0.817 on HIP. The CUDA/HIP kernel scaled the base by a fixed `1 - 0.2 coat_darkening`,
   whereas OpenPBR uses the albedo-aware ratio `(1 - Kcoat)/(1 - Ebase Kcoat)`, which
   leaves a white base unchanged. Vulkan read `coat_darkening` from the `thin_walled`
   slot (`.w` instead of `.z`), and the input never crossed tydra or the C render API. All
   GPU path tracers now use the spec ratio. Coat now measures 0.9994 on VK and 0.9999 on HIP.
   Parity follow-up (LightUSD, 2026-11-20): the darkening now multiplies the base-layer
   throughput (diffuse, sheen and base specular) instead of the base colour. The GPU
   tracers also apply the OpenPBR graph's coat remap of the base specular: the base IOR
   becomes relative to the coat IOR (1.5/1.5 gives F0 = 0 under a full coat) and the base
   roughness is raised toward the coat's. The remap was missing, and it was the larger part
   of the old gap. It applies to non-transmissive surfaces only, so coated glass keeps its
   refraction IOR. Gray 0.5 base, 512 spp:

   | case | CPU | VK | HIP |
   |---|---|---|---|
   | `coat_darkening = 0` | 0.5266 | 0.5326 | 0.5326 |
   | spec darkening | 0.3090 | 0.3147 | 0.3146 |
   | white coat | 0.9989 | 0.9998 | 1.0004 |

   Cause of the CPU's effective Kcoat of 0.63: the OpenPBR nodedef default `coat_ior` is
   1.6 (`open_pbr_surface.mtlx`, MaterialX 1.39), while LightUSD's tydra default was 1.5.
   A debug print in LightRT showed `K = 0.6302` (1.6) against 0.573 (1.5). The tydra
   OpenPBR extraction now defaults `coat_ior` to 1.6 (standard_surface stays at 1.5, as in
   the graph compiler). The base is also attenuated by the coat's directional albedo,
   `(a f0 + b) comp`, and the coat lobe is scaled by `comp`, as in LightRT's
   `coat_substrate_attenuation`.

   Plain-diffuse bias (fixed, LightUSD `GPU path tracers: base-layer Fresnel F90`): a gray 0.5
   diffuse with specular weight 0 read 0.5031 on both GPUs because Schlick's grazing term
   reached 1 regardless of the weight. The base Fresnel now uses F90 = specular weight for
   dielectrics, as LightRT does. It reads 0.5001 (CPU 0.4993).

   Residual 0.006 (narrowed, not fixed). A black base isolates the specular lobe, white
   uniform environment, 1024 spp, `rt` against the CPU:

   | case | CPU | VK |
   |---|---|---|
   | coat only, ior 1.6, roughness 0 or 0.2 | 0.0536 | 0.0589 |
   | coat only, ior 1.5 | 0.0403 | 0.0457 |
   | coat only, ior 2.0 | 0.1114 | 0.1162 |
   | coat only, roughness 0.5 / 1.0 | 0.0504 / 0.0213 | 0.0525 / 0.0223 |
   | no coat, base specular, ior 1.5 (`z3`) | 0.0403 | 0.0457 |
   | no coat, specular colour 0.5 (`y1`) | 0.0202 | 0.0259 |
   | no coat, specular weight 0.5 (`y2`) | 0.0203 | 0.0228 |

   The CPU matches the exact Fresnel reflectance (0.0403 for n = 1.5). The GPU over-reflects
   by about +0.0055 for near-mirror lobes. The excess is not a coat effect (it appears with no
   coat). It does not scale with F0 or the specular colour (`y1`: F0 halved, excess unchanged),
   but it halves with the specular weight (`y2`), which is F90. Roughness shrinks it (+0.001 at
   roughness 1). A Python replica of the GPU sampler and estimator (NDF sampling, uncorrelated
   Smith G) is unbiased (0.01997 for F0 = 0.02), so the bias is not in the lobe sampling
   Further probes (2026-11-20): white metal (F0 = F90 = 1) reads 0.9996 on VK and 0.9972 on the CPU;
   a gray metal (F0 = 0.5, F90 = 1) reads 0.5023 against 0.4988, an excess of +0.0035. The excess of
   every case fits `(F90 - F0) × c` with `c ≈ 0.0056 .. 0.0070`: dielectric (1 - 0.04) × 0.0056,
   gray metal (1 - 0.5) × 0.0070, white metal 0. That is an effective average of `(1 - vh)^5` near 0.006 over
   the lobe, which a near-mirror lobe seen at near-normal incidence should not have (it would need
   `vh ≈ 0.64`). So the Fresnel grazing term is weighted more than the geometry implies, or `vh` is not
   the view-to-half cosine in some evaluation path. Not isolated: the lobe sampling formulas and the MIS
   weights are consistent on paper, and NEE cannot be switched off for a pure specular surface.
   formulas. The cause is still open. Candidates: the environment light-sampling path, or the
   F90 term in `ptEvaluateReflection` for directions far from the mirror direction.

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

## Rough-glass bisection (2026-11-20)

`glass_r03` (transmission 1, roughness 0.3): Vulkan RT 1.0137, HIP 0.9960, CPU 0.985.  Two diagnostic materials in `furnace_sweep.py`:

| material | rt | hip |
|---|---|---|
| `glass_r03_nospec` (specular_weight 0: no reflection lobe) | 1.0001 | 1.0001 |
| `glass_r03_ior1` (IOR 1: no interface, reflection lobe F ≈ 0) | 1.0001 | 1.0001 |
| `glass_r03` | **1.0137** | 0.9960 |

So the excess needs the rough reflection lobe next to the smooth refraction, and it is Vulkan-specific: `ptEvaluateReflection`, `ptGgxDirectionPdf`, `ptSampleGgx`'s
pdf convention and the lobe-selection branch are textually the same in `raytrace.comp` and `raytracer_kernel_src.txt`.  Remaining suspects (not yet
checked): the reflection-sample weight `reflection * nl / mixturePdf` against the NEE `mis` on the glossy branch (the CUDA kernel skips the environment
NEE when `reflectionFraction < 0.08` and `maxDepth <= 6`, Vulkan always samples it, so the NEE/BSDF MIS pair is exercised only on Vulkan), and
`ptShadowVisibility` through the sphere.  Next step: Vulkan with the NEE disabled for glass (expect 0.99x).

### Resolved (2026-11-20)

Cause: the Vulkan environment next-event shadow ray passed through glass (`swPtVisibility` / `ptShadowVisibility`, `mode > 1.5`, colored
transmission), while the BSDF path already carries the environment light through the smooth refraction, so the light counted twice. Environment
sampling (`lightIndex == 32`) now treats transmissive hits as occluders in both Vulkan shaders (`raytrace.comp`, `raytrace_swbvh.comp`).
`glass_r03` rt 1.0137 -> 0.9959 (HIP 0.9960, CPU 0.985); all 13 Vulkan furnace rows pass, `KNOWN_FAIL` is empty.
