# Suspected: the Vulkan path tracers decode UsdPreviewSurface diffuseColor as sRGB

Status: suspected (2026-11-17), not yet confirmed in code. Not sent upstream.

In the furnace (uniform dome radiance 1), a UsdPreviewSurface sphere with `diffuseColor =
(0.5, 0.5, 0.5)` renders with interior mean 0.2831 (compute-BVH) and 0.2354 (ray query). A
linear 0.5 diffuse albedo plus the dielectric specular lobe should give about 0.53. The
values match sRGB-decoding the input (0.5 -> 0.214 linear, plus about 0.07 specular). USD
`color3f` shader inputs are linear unless a colour space is authored, so the colour may be
decoded twice: once on upload and again as if it were texture data. White (1.0) is unaffected,
which is why the white furnace never showed it. To check: trace `diffuseColor` from the material
upload (`mat(mid, 0)`) to `resolvePtSurface`, and compare with the CPU renderer and with
MaterialXView on the same asset.
