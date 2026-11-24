# Coarse route for the grazing sliver mass (2026-11-25)

Corrected lobe power (see `check_cap_mass.py`): on the grazing sliver the reflected
direction is below the horizon, so the only lobe is transmission with
`1 - F(c) ≈ 0.32 c` for the entering IOR pair η = 2/3.  Measured at α = 0.15, μ = 1/16:

```
rho        unweighted UV mass   lobe-weighted mass
1e-3       1.25e-5              3.0e-10
1e-2       1.27e-3              3.0e-8
```

Thus a COARSE unweighted mass bound suffices: with `rho = 1e-2`, any
`mass(c<rho) < 0.03` gives `weighted mass < 0.01*0.03 = 3e-4`, which fits the proved
`sampling_energy_alpha015_grazing` budget (eg = 11/10000, beta = 3/10000).  Numerically
`mass ≈ 1.3e-3`, a factor ~23 below that target.

## Needed analytic inequality

It would suffice to prove `c >= 0.11*(1-v)` for view cosine 1/16 and α = 0.15 on the
whole UV square: then `mass(c<rho) <= rho/0.11 ≈ 0.09` (too weak for 0.03 at rho=1e-2),
while the sharper `c >= 11*(1-v)^2` on `v >= 0.99` plus `c >= 0.012` on `v <= 0.99`
would give `mass <= sqrt(rho/11) + 0.01 ≈ 0.04`, close to the target.  The exact cap-map
algebra for these bounds is the remaining analytic task; earlier p=3/2 slope-plane
reduction was formally corrected as invalid.

Status: no mass certificate, no `sampling_energy_alpha015_certified`, no herr replacement.
