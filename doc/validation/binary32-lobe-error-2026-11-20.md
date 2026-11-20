# Binary32 lobe-evaluation error: what is proved (2026-11-20)

`--energy-mode conservative` scales the glass lobes by `s = 1/(E_up + 1e-3)`. The `1e-3` reserve
has to cover (a) one final binary32 rounding and (b) the relative error of the evaluated lobes.
`AlbedoTableCert.scaled_relative_lobe_error_le_one` proves the energy bound given a uniform
relative lobe error `ρ` with `(ρ + 2⁻²⁴)·E_up ≤ 1e-3`. `native_lobe_budget_ok` takes `ρ ≤ 2.56e-4`
from the measured `f32_lobe_error`. This note covers the part of `ρ` that is now proved.

## New Lean modules

* `LobeErrorCalculus.lean`: a forward-error calculus over the standard rounding model
  `fl(r) = r(1+δ)`, `|δ| ≤ u`. `rel_mul`, `rel_div` (denominator error below one),
  `rel_add_nonneg` and `rel_sqrt` turn operand relative errors into the result's. No `sorry`.
* `LobeErrorGgx.lean`: the GGX normal distribution `D = a²/(π d²)`, `d = (1-h²) + a²h²`, evaluated as
  `ggx_D` does. The input `ĥ²` has an *absolute* error at most `E`.
  * `rel_d`: `d` has relative error at most `epsD = (1+u)(E(1+u)/a² + E + 3u + u²) + u`,
    because `d ≥ a²`.
  * `rel_D`: the full `D` with the rounded `â²`, `π̂`, `d̂²`, product and quotient.
  * `epsDtotal_alpha_tenth`: with `E = 8u` and `a² ≥ 1/100`, the relative error of `D` is at most
    `2.5e-4`. This is the regime of the empirical `f32_lobe_error` test (roughness at least 0.3).
  * `epsDtotal_table_minimum`: at the low end of the table (`α = 1/64`, `a² = 2⁻¹²`) the bound is at
    least `3e-3`.

## What it means

The relative error of `D` scales like `E/a²`, where `E` is the absolute error of `(n·h)²`. At the
lowest certified roughness the proved bound exceeds the `1e-3` reserve three times over, so the
reserve is **not justified there by a uniform relative bound**. The empirical test never looked
below `a² ≈ 0.008`. Either the conservative domain is restricted to `α` at which the budget holds, or
the reserve is raised, or a different argument is used (the error moves the peak of `D` instead of
creating energy, which a uniform relative bound cannot see).

## Not proved

* The Smith `G2` term has the same `1/a²` structure (its square-root arguments are at least `a²`)
  but is not analysed.
* The Fresnel factor `1 - F` is a difference of near-equal terms (`η cos - cos θt`), so it needs an
  absolute-error argument. The Jacobian `ih/(η² h²)` and the direction inputs (`E`, the error of
  `(n·h)²`, is a hypothesis) are also open. The existing `Checked*Roundoff` modules bound the
  direction errors but are not yet connected to `E`.
* Subnormal results: the model assumes normal-range intermediates.
