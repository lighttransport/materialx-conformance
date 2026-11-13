# Official MaterialX examples with remaining CPU image differences

Status: open. The optional `--include-known-differences` mode in
`scripts/materialx_view_compare.py` reproduces the cases below against
MaterialX 1.39.6 `MaterialXView`. The normal 62-scene gate excludes them and
retains the existing RMSE and channel-bias limits.

| Example | RMSE | Channel mean (R, G, B) | Notes |
| --- | ---: | --- | --- |
| `OpenPbr/open_pbr_pearl.mtlx` | 0.032038 | (−0.034867, −0.029095, −0.026284) | Subsurface + coat + thin film combination |
| `StandardSurface/standard_surface_glass.mtlx` | 0.046249 | (+0.044668, +0.044668, +0.044668) | Two-bounce path-traced transmission |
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
bounces to include sphere entry and exit. The measurements do not identify a
single cause for the pearl or jade differences. The independent passing
comparisons and details are in
[the 2026-11-14 validation report](../../doc/validation/materialxview-2026-11-14.md).
