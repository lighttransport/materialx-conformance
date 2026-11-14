# Official MaterialX examples with remaining CPU image differences

Status: RESOLVED 2026-11-14 (kept for history).

Resolution: `bsdf.c` applied a Disney/Burley normalized-diffusion shape to subsurface; MaterialX's genglsl `mx_subsurface_bsdf` renders indirect subsurface as plain tinted diffuse. The shape is now opt-in (`-DMTLX_SSS_NORMALIZED_DIFFUSION=1`). Pearl RMSE 0.032038 -> 0.010355, jade 0.009777 -> 0.006810 with channel biases < 0.002; both are in the normal gate (64 cases).

Original report: The optional `--include-known-differences` mode in
`scripts/materialx_view_compare.py` reproduces the cases below against
MaterialX 1.39.6 `MaterialXView`. The normal 63-scene gate excludes them and
retains the existing RMSE and channel-bias limits.

| Example | RMSE | Channel mean (R, G, B) | Notes |
| --- | ---: | --- | --- |
| `OpenPbr/open_pbr_pearl.mtlx` | 0.032038 | (−0.034867, −0.029095, −0.026284) | Subsurface approximation is the main measured contributor |
| `StandardSurface/standard_surface_jade.mtlx` | 0.009777 | (−0.002449, −0.014348, −0.006736) | Green channel mean exceeds the bias limit |

To reproduce, configure the MaterialXView and LightUSD renderer paths and run
from the conformance repository:

```sh
scripts/xctest.sh python3 scripts/materialx_view_compare.py \
  --viewer "$MATERIALX_VIEW" --materialx-root "$MATERIALX_ROOT" \
  --lusdrender "$LUSDR_RENDER" --include-known-differences
```

The probe uses a 128×128 sphere under a uniform white environment, fixed seed,
1,024 LightUSD path samples and a central masked comparison. Glass uses two path
bounces to include sphere entry and exit. The Standard Surface glass difference in the initial probe was resolved by
preventing Fresnel reflection from being sampled in both the specular and
transmission branches. It now passes at RMSE 0.009449 with two path bounces and
is included in the normal 63-scene gate. An ablation that sets `subsurface_weight=0` reduces pearl RMSE to 0.010355
with near-zero channel bias. Turning off thin film leaves RMSE at 0.032170;
disabling coat increases it to 0.047416. The current renderer's simplified
diffuse approximation does not match the full subsurface closure. The cause of
the jade bias remains unresolved. The independent passing
comparisons and details are in
[the 2026-11-14 validation report](../../doc/validation/materialxview-2026-11-14.md).
