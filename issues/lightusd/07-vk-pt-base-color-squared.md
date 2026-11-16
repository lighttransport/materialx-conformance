# The Vulkan path tracers squared the authored base colour (not sRGB)

Status: fixed locally 2026-11-17 in LightUSD `raytrace.comp` and `raytrace_swbvh.comp`
(commit to follow). Originally suspected as sRGB decoding. Not sent upstream.

Symptom: in the white furnace, a UsdPreviewSurface sphere with `diffuseColor = (0.5, 0.5,
0.5)` rendered at an interior mean of 0.28 in both Vulkan path tracers, against about 0.52
expected (0.5 diffuse plus the dielectric specular). 0.28 is close to sRGB-decoding 0.5
(0.214 + 0.07), which suggested the original hypothesis.

Cause: `core_scene_loader.cc` publishes the canonical Tydra realtime-PBR record in two places.
`dm.lightRtOpenPBR` becomes the `lrt` rows, and its base colour is mirrored into
`dm.baseColor` (`mat(mid, 0)`) "in lockstep". Both Vulkan shaders computed
`s.base = mat(mid,0).rgb * baseTexture * lrt(mid,0).rgb * lrt(mid,0).w` whenever the OpenPBR
rows are active, so a constant colour was applied twice (0.5 -> 0.25). White (1 * 1) and
textured materials (the CPU sets the record's base colour to 1 when a base texture is bound)
were unaffected, which is why the white furnace never showed it. The HIP kernel assigns the
record's colour instead of multiplying, and was correct.

Fix: when the OpenPBR rows are active, `s.base = lrt(mid,0).rgb * lrt(mid,0).w *
baseTexFactor`, so the record replaces the mirrored constant instead of multiplying it.

Validation, grey furnace on the RX 9070 XT (64x64, 56 spp), interior / rim:

| Path tracer | Before | After |
| --- | --- | --- |
| Vulkan compute-BVH | 0.2831 / 0.3367 | 0.5223 / 0.5515 |
| Vulkan ray query | 0.2354 / 0.2959 (also tinted, issue 06) | 0.5223 / 0.5524 |
| HIP | (correct) | 0.5223 / 0.5541 |
