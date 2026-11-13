# Metallic OpenPBR differs from MaterialXView

Status: reproduced. With a uniform white environment, a central sphere crop,
base color `(0.2, 0.4, 0.6)`, specular roughness 0.45, coat weight 0.65,
coat roughness 0.35 and coat darkening 0.7, metalness 0.5 yields linear RMSE
0.052400 and mean RGB errors `(-0.008397, -0.035459, -0.082817)`; metalness 1
has RMSE 0.016186 and means `(-0.003102, -0.011813, -0.024309)`. Both exceed
the unchanged 0.01 absolute channel-mean limit. Similar dielectric cases
now pass; LightRT's legacy OpenPBR metal and mixed-metal response remains an
approximation and requires investigation.

Run `scripts/materialx_view_compare.py --strict-coat` with MaterialXView and
LightUSD paths under LightUSD's `scripts/xctest.sh`. The viewer is 8-bit sRGB,
the CPU path tracer uses linear PFM and 1,024 samples, and sphere meshes differ.
See [the validation report](../../doc/validation/materialxview-2026-11-13.md)
for matching, thresholds and limitations.
