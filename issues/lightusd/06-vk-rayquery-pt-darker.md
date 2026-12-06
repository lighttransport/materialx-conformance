# The Vulkan ray-query path tracer renders surfaces ~19% darker than compute-BVH and HIP

Status: open, cause not found (2026-11-17). LightUSD `568a33a15` (local). Not sent upstream.

White-furnace sphere (uniform dome radiance 1, UsdPreviewSurface white diffuse, roughness 0.3),
64x64, 56 spp, RX 9070 XT, pt-max-depth 4. Ray query: `LUSDVIEW_RT_ALLOW_COLD_COMPILE=1`, which
runs the fast shader. Compute-BVH: `LUSDVIEW_RT_FORCE_SW=1`.

| Case | Compute-BVH | Ray query | Ratio |
| --- | ---: | ---: | ---: |
| white diffuse, depth 1 (NEE only) | 0.1780 | 0.1436 | 0.807 |
| white diffuse, depth 2/4 | 1.0004 | 0.8095 | 0.809 |
| white metal, depth 4 | 0.9854 | 0.7905 | 0.802 |
| white diffuse, dome 0.5 | 0.5002 | 0.4048 | 0.809 |
| grey (diffuseColor 0.5), interior / rim | 0.2831 / 0.3367 | 0.2354 / 0.2959 | 0.83 / 0.88 |

HIP gives 1.0009 for white diffuse at depth 4, matching compute-BVH. Backgrounds are exact in
every case, so the dome radiance and the camera-miss path are correct.

Ruled out:
- light-row stride (both use 20) and the colour-only dome lookup (same code);
- material selection: the ray-query sphere follows the authored colour;
- the opacity-to-transmission path: an explicit `opacity = 1` gives the same output;
- the path-tracer source: `glslc -E` of the full and fast builds differs in the path tracer only
  in the material-graph evaluators, which are unused here;
- the environment NEE and MIS code (same as compute-BVH).

The full variant could not be compared: its cold RADV compile exceeded 25 minutes.

Likely next step: instrument `raytrace.comp`, for example by writing the s.base, f0, NEE and
bounce terms of the centre pixel to a debug buffer, or check accumulation and sample counting
for the ray-query pipeline. The ratio is close to constant for white materials but not for grey,
so a pure accumulation-count error is not certain either.

## Root cause found and fixed (2026-11-17)

Found by instrumenting `raytrace.comp`: a compile-time `LUSDVIEW_PT_DEBUG` switch returns a single
quantity at the first path-tracer hit. The fast SPIR-V was rebuilt for each mode and embedded,
with one 64x64 render per mode on the RX 9070 XT. The compute-BVH shader was instrumented the same
way (`LUSDVIEW_RT_FORCE_SW=1`).

| Mode | Quantity | Ray query | Compute-BVH |
| --- | --- | --- | --- |
| 1 | resolved `s.base` | **0.8** | 1.0 |
| 2 | metallic, transmission, subsurface | 0, 0, 0 | |
| 3 | diffuse, transmission+subsurface, glossy+coat energy | 0.8, 0, 0.04 | |
| 5 | `mat(mid,0).rgb` | 1.0 | |
| 6 | base texture scale, bias, texture id | 1, 0, -1 | |
| 7 / 8 | OpenPBR flag, row 0 w, material id / row 0 rgb | 1, 1, 1 / 1.0 | id 1, flag 1, row 0 1.0 |
| 9 | graph route 0, node count, opcode | -1, 0, 0 (no graph) | |
| 10 | `insts[iid].tint.rgb` | **0.8** | |

Cause: `resolvePtSurface` ended with `s.base *= ii.tint.rgb`, multiplying the per-instance
display-colour tint (default 0.8) into the base colour of every bound material. The compute-BVH
and HIP path tracers apply the tint only to material-less hits; the ray-query shader's own
material-less path also does, through its early return. Fix: remove the trailing multiply. RX 9070 XT
furnace after the fix: interior 1.0010, rim 0.9832, background 1.0000, matching compute-BVH
(1.0004 / 0.9852) and HIP (1.0009 / 0.9842). It also explains the grey case's different ratio:
the tint scales the diffuse lobe but not the dielectric specular lobe.
