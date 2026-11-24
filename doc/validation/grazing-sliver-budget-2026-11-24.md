# Grazing sliver budget for the herr replacement (2026-11-24)

## Geometry proved in Lean

`MtlxSpec/Extension/ReflectionHorizon.lean` proves
`reflected_below_horizon_herr`: for unit half vector `h` with `0 < view·h < 1/100`
and `view_z = 1/16`, the reflected direction `2(view·h)h − view` has negative z.
So the grazing sliver carries **no reflection lobe**; its lobe power is at most the
transmission factor `1 − F`. Umbrella build 10,313/10,313; all three new theorems
`#print axioms` clean.

## Budget (numeric, `check_cap_mass.py`)

At α = 0.15, μ = 1/16, η = 2/3:

| ρ | unweighted mass | lobe-weighted mass | old split budget 1/1600 + β |
|---|---|---|---|
| 1e-4 | 0 (below grid) | 0 | 6.25e-4 |
| 1e-3 | 1.25e-5 | 3.67e-6 | 6.287e-4 |
| 1e-2 | 1.27e-3 | 3.72e-4 | 9.97e-4 |

All are below the 3/2000 = 1.5e-3 reserve. With the sharper uniform Fresnel bound
`epsFsharp_tight ≤ 1/1000` (valid for all c at entering IOR, unlike `errF` whose
c = 1/100 instance is ≈1/300), a good set `c ≥ ρ` needs only
`eg ≈ 1/1000 + 1/10000 + 1e-7 ≤ 11/10000`; with `beta = 3/10000` the budget is
`11/10000 + 3/10000 = 1.4e-3 < 1.5e-3`.

## Remaining obligation

Certifying `∫_{Gᶜ} f dμ ≤ 3/10000` in Lean. The parameterised UV-partition certificate
(`SamplingSliverSet`, `Check/SliverPartition`) is sound and converges at moderate views,
but at the grazing herr cell it returns `upper = 1/1` through depth 6 (see
`sliver-mass-certificate-2026-11-24.md`). An analytic cap-mass lemma, or a weighted leaf
with a certified lobe-power enclosure, is still needed. No `herr` replacement is claimed.
