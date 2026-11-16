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
