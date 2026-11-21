# Binary32 lobe-evaluation error: what is proved (2026-11-20)

`--energy-mode conservative` scales the glass lobes by `s = 1/(E_up + 1e-3)`. The `1e-3` reserve
has to cover (a) one final binary32 rounding and (b) the relative error of the evaluated lobes.
`AlbedoTableCert.scaled_relative_lobe_error_le_one` proves the energy bound given a uniform
relative lobe error `ρ` with `(ρ + 2⁻²⁴)·E_up ≤ 1e-3`. `native_lobe_budget_ok` takes `ρ ≤ 2.56e-4`
from the measured `f32_lobe_error`. This note covers how much of `ρ` is now proved, and it
corrects an earlier version of this note.

## Summary (final state, 2026-11-20)

**Proved in Lean (no `sorry`).** A forward-error calculus bridged to the executable `Binary32` operations; per-factor
bounds for `D` (`rel_D`, `rel_D_gen`), `G2` (`rel_G`), the dielectric Fresnel factors (`fres_*`, `sharp_F`, `sharp_F_abs`,
`fres_ge_F0`), the half vector (`half_E`, `half_nh`, unit-length bounds); the transmission-lobe composition (`lobeT_rel`);
the link from pointwise lobe errors to albedo errors over the visible-normal measure (`integral_float_error(_general)`,
`weighted_albedo_error`); and the energy bound from the lobe integrands (`conservative_le_one_from_lobes(_max)`,
`conservative_le_one_additive`), with a reserve of `3/2000`.

**Numerical certificates (quadrature, not Lean).** The direction-weighted means `ρ̄`, the true `R`, `T` and the bad-set mass `β`
(`scripts/lobe-error/`). With exact per-direction magnitudes the weighted proved-style error is below the `1.5e-3` reserve for
both estimator paths on both IOR sides when `α ≥ 0.15`, `μ ≥ 1/16` (sampling path alone: `α ≥ 0.09`).

**Second IOR pair** (relative-error version; superseded by the absolute-error section below) (`η = 5/8` entering, `1.6` exiting; `domain_table_58_85.txt`, `eval_full_58_85.txt`): entering is below the reserve
everywhere (sampling `≤ 9.6e-4`, evaluation `≤ 1.0e-3` for `α ≥ 0.15`); exiting at `n = 1.6` is below it for the evaluation path
(`α ≥ 0.15`) and for the sampling path **except near-normal views** (`μ = 0.9`: `1.6e-3 .. 2.2e-3` for `α ≥ 0.15`), where a reserve
of about `2.3e-3` would be needed. That corner rests on the empirical test.

**Empirical.** `0.09 ≤ α < 0.15` on the evaluation path (the `E/a²` of `D`) and the table cells below `μ = 1/16` rest on
`f32_lobe_error` (`2.56e-4`); the closed claim is on the entering and exiting sides of one IOR pair per table row, not for
every cell of the certified table.

**Not proved.** The values of the weighted integrals in Lean (needs a rigorous quadrature certificate); the double-precision
layer beyond a hypothesis-level model; the domain factor bound `10⁻⁴` of `chain_side_condition` itself (checked by sampling, smallest `1.25e-3`).

**Scope of the energy theorem.** `conservative_le_one_*` applies to table cells with `up + δ ≤ 1` (certified, rescaled by
`s = 1/(up + δ)`). For uncertified cells (`up ≈ 1`) conservative mode uses `s = 1` (single scatter), which is `≤ 1` only up to the
float error `ρ E` (`≲ 1e-3` when the true albedo `E` is near 1); that case is not claimed.

**Code state.** `CERT_ALBEDO_RESERVE = 1.5e-3` and `CERT_ALPHA_MIN = 0.09` (LightRT `bsdf.c`, vendored in LightUSD). Raising
`CERT_ALPHA_MIN` to `0.15` would make the proved-style claim total. The GPU/CPU furnace gaps that were attributed to the GPU
were a camera-framing artifact of the harness (`gpu-furnace-2026-11-19.md`, finding 0); the real GPU gap is rough glass
(smooth refraction), recorded as a `KNOWN_FAIL`.

The sections below are chronological; where a table is marked superseded, the "Exact-magnitude certificates" section is final.

## Lean modules (no `sorry`)

All use the standard model `fl(r) = r(1+δ)`, `|δ| ≤ u = 2⁻²⁴`, with normal-range intermediates.

* `LobeErrorCalculus`: `rel_mul`, `rel_div`, `rel_add_nonneg`, `rel_sqrt`.
* `LobeErrorAbs`: `abs_sub_round`, `rel_of_abs` (absolute error against a lower bound),
  `abs_div_round`, `abs_square_round`.
* `LobeErrorGgx`: `rel_d`, `rel_D`: `D = a²/(πd²)`, `d = (1-h²)+a²h²`, with input error `E` on `h² = nh²`.
  The relative error of `d` is about `E/a²`, because `d ≥ a²`.
* `LobeErrorG`: `rel_q`, `rel_G`: Smith `G2`. The square-root arguments satisfy `q ≥ v²` as well as
  `q ≥ a²`, so the error does **not** depend on roughness. `epsG_small`: at most `3e-6`.
* `LobeErrorFresnelT`, `LobeErrorFresnel`: `fresnel_dielectric`.
  * `t = √(1 - η²(1-c²))` needs a margin `Δ ≥ δ0` from total internal reflection (`fres_t`).
  * `rs`'s numerator cancels, but `(ηc - t)(ηc + t) = η² - 1`, so `|ηc - t| ≥ |η²-1|/(η+1)`.
  * `rp` can vanish (Brewster), so it is tracked in absolute error; its denominator is at least `c + ηt`.
  * `F ≥ ½(κ/(η+1)²)²`, `1 - F ≥ 4ηct/(η+1)²`. `fres_F`, `fres_F_rel`, `fres_T_rel`.
* `LobeErrorFresnelNum`: entering (`η = 2/3`, `c ≥ 1/64`): `F` at most `4e-4`, `1 - F` at most `7e-4`.
  Exiting (`η = 3/2`, `c ≥ 9/10`, margin `Δ ≥ 1/2`): `F` at most `1e-3`, `1 - F` at most `1e-4`.
* `LobeErrorHalf`, `LobeErrorHalfNum`: the half vector `hraw = wo + wi/η`, `h² = |hraw|²`,
  `h = hraw/√h²`, `nh = N·h`, `nh²`: `half_E` bounds the absolute error `E` of `nh²`. For unit
  `wo`, `wi`, `|hraw| ≥ |1 - 1/η|`: entering `E ≤ 2.1e-5`, exiting `E ≤ 1.8e-5`.

## Correction

The first version of this note used `E = 8u ≈ 4.8e-7` in `epsDtotal_alpha_tenth` and said the
empirical `2.56e-4` was "proved for that regime". The proved `E` is about 40 times larger
(`≈ 350u`), so that corollary is conditional on an `E` bound that the proof does not give.
It is kept, relabelled as conditional.

## End-to-end result

With the proved `E ≈ 2.1e-5`, `D` has relative error at most:

| `a² = α²` | roughness | bound |
|---|---|---|
| ≥ 1/2 | ≥ 0.84 | 1.3e-4 |
| ≥ 1/10 | ≥ 0.56 | 5e-4 |
| ≥ 1/100 | ≥ 0.32 | about 4e-3 |
| 2⁻¹² (table minimum) | 0.35 (`α = 1/64`) | about 0.2 |

`G2` adds at most `3e-6`; `F` and `1 - F` add the figures above on their domains. The product of
the factors adds their relative errors, so the proved total `ρ` is dominated by `D`.

So a rigorous worst-case forward bound covers the `1e-3` reserve only for `a² ≳ 1/10`
(`α ≳ 0.32`). Below that, and near the critical angle, it does not. The measured `2.56e-4`
(roughness 0.3 to 1) is about a factor of 10 below the worst case and remains empirical.
Ways forward: restrict the conservative domain, raise the reserve, or argue on the integral
(the error moves the peak of `D` and the branch `sint2 ≥ 1` on a sliver of width `≈ u`, which
cannot create energy of that size, but a uniform relative bound cannot see it).

## Closing the chain (`LobeErrorTotal`)

`lobe_product_rel` composes `G2 · (1-F) · D · K` through `rel_mul` (`K` = the unproved remaining
factors `g1`, `oh/nv`, the Jacobian, `1/nl`). `lobe_sum_rel` bounds the sum of the two lobes by the
larger relative error. `conservative_le_one` feeds that into
`AlbedoTableCert.scaled_relative_lobe_error_le_one`: with per-lobe errors `ρR`, `ρT` and one final
rounding, the conservative-mode result is at most one whenever
`(max ρ + u(1 + max ρ))·up ≤ δ`. `lobe_budget_entering_half`: with the proved bounds
`G2 ≤ 3e-6`, `1-F ≤ 7e-4`, `D ≤ 1.3e-4` (`a² ≥ 1/2`) and an **assumed** `K ≤ 1e-4`, the product error is
below `9.6e-4`, inside the `1e-3` reserve. At `a² ≥ 1/10` (`D ≤ 5e-4`) the total is about `1.3e-3`
and the budget is not met.

## Bridge to the executable semantics and the remaining factors (2026-11-20, later)

* `LobeErrorBridge`: `Fl` is no longer only a model. `mul_Fl`, `add_Fl`, `sub_Fl`, `div_Fl`, `sqrt_Fl`
  prove `Fl 2⁻²⁴` for the executable `Binary32` operations, under the normal-range side condition
  (`|r| ≥ 2⁻¹²⁶` or `r = 0`, below overflow; `sqrt` of a positive finite input needs none). The calculus
  rules are instantiated in `f32_mul_rel`, `f32_div_rel`, `f32_add_rel`, `f32_sqrt_rel`.
  Zero results are exact; the only excluded case is underflow into the subnormal range.
* `LobeErrorK`: `lobeT_rel` composes the whole transmission lobe
  `(G2/g1) · (1-F) · ((D·g1)·oh/nv) · (-ih/((η η)·h²)) / nl`. The float `g1` is used twice and cancels. The dot
  products `nv`, `nl`, `oh`, `ih` use `dot3_rel` (absolute error from `dot3_abs`, relative under a lower bound).
* `LobeErrorKNum.transmission_lobe_entering`: on the entering side (`η = 2/3`) the lobe has relative error at
  most `9.9e-4` **on a restricted direction set**: `a² ≥ 1/2`, `nv, nl ≥ 1/16`, `oh, |ih| ≥ 1/2`, Fresnel
  margin `Δ ≥ 5/9`. The assumption `K ≤ 1e-4` of `LobeErrorTotal` is replaced by this statement.
  The bound is tight against the `1e-3` reserve; the Fresnel `1 - F` term (`7.7e-4`) dominates, and it grows
  with the relative error of `oh`, which it takes as its cosine.
* The native scale `s` is computed in double (`1.0 / fmin(1.0, up + 1e-3)`) and cast to float once, so
  its own rounding is `~10⁻¹⁶` and the single final float rounding is already in the budget.

## Reflection lobe and unit-length hypotheses (A3, A4)

* **Unit length (`LobeErrorUnit`)**: `hraw_sq_lower` bounds `|wo + wi/η|²` from the squared norms alone
  (reverse triangle inequality through Cauchy-Schwarz). For float vectors with squared norm within `1e-6` of one:
  `m_entering` gives `|hraw| ≥ 0.499` (`η = 2/3`) and `m_exiting` `|hraw| ≥ 0.33` (`η = 3/2`). The half-vector
  numerics now use `m = 499/1000` (`k_E`, `k_eoh`, `k_eh2`, `k_hES`), and the transmission bound of
  `transmission_lobe_entering` (9.9e-4) is unchanged by it.
* **Reflection lobe (`LobeErrorR`)**: `specular_closure_response_ex` evaluates `D`, `G` and the Fresnel
  reflectance in **double** from float inputs `nv`, `nl`, `nh`, `vh`, `hx = sqrtf(1 - nh²)`. Its error is an
  *input layer* (float inputs through exact smooth functions) plus about a dozen double roundings of `2⁻⁵³`.
  Proved: `G_input_rel` (`rel_G` at `u = 0`), `F_input_rel` (the Fresnel chain at `u = 0`), `d_input`
  (`d = hx²/α² + nh²` from the float `nh`, error `errDRefl`), `half_nh` (absolute error of the float `nh`, split
  out of `half_E`), and `lobeR_input_rel` (assembly `F · 1/(π α² d²) · G / (4 v l)`).
* **Result**: with `a² ≥ 1/2`, `nv, nl ≥ 1/4`, `|wo + wi| ≥ 1/2` (`vh ≥ 1/4`), the input-layer chain gives about `2%`
  relative error for the reflection lobe. That is **not** within the `1e-3` reserve. It comes from the Fresnel
  factor: the chain bounds `|rs|, |rp| ≤ 1` and `F ≥ 0.02`, while the true values at `c = 1/4` are about `0.7`, `0.5`,
  `0.27`. `G` (`7e-6`) and `D` (`5e-5`) are small. The double layer is not formalized (about `10⁻¹⁴`).
  So the transmission lobe is closed on a restricted set and the reflection lobe is not.
* **Sharper Fresnel bound (`sharp_F`, `F_input_sharp`, `fres_parts`)**: the first accounting divided the absolute error
  of `F` by a worst-case `F ≥ 0.02` and bounded `|rs|, |rp| ≤ 1`. Since `x = rs² ≤ 2F` and `y = rp² ≤ 2F`, the `rs²`
  error is taken *relative* (cost `ε_rs2`, not `ε_rs2/F`), and `|rp| ≤ √(2F) ≤ S·F` replaces `|rp| ≤ 1`
  (`S = 10` for `F ≥ 0.02`). `epsFsharp u eR2 A S Fmin = eR2 + ey + u(1 + eR2 + ey)`,
  `ey = T + u(1 + T)`, `T = A·S + A²/(2 Fmin)`. At `ec = 33/10⁶` the Fresnel factor has relative error `≤ 2.1e-3`
  (`r_eF`), against `2.1e-2` before; the reflection lobe is `≤ 2.3e-3` (`reflection_lobe_input_entering`).
* **Weighted sum (`lobe_sum_weighted`, `conservative_le_one_weighted`)**: with a reflection share `R ≤ λ(R + T)` the
  sum error is `(ρT + (ρR - ρT)⁺ λ)(R + T)`, not `max(ρR, ρT)(R + T)`. With `ρT = 9.9e-4` and `ρR = 2.3e-3`:
  `λ = 0.05` gives `1.06e-3`, `λ = 0.1` gives `1.12e-3`, and `λ = 0.26` (the Fresnel reflectance at `nv = 1/4`)
  gives `1.34e-3`. All exceed the `1e-3` reserve, so the proved domain needs a reserve of about `1.5e-3`
  (or a restriction to `nv ≥ 1/2`, `λ ≈ 0.09`, which still gives `1.11e-3`).
* **Fresnel monotonicity (`fres_ge_F0`)**: `F ≥ F0 = ((η-1)/(η+1))²` for all `c, t > 0` whenever
  `k(η) = -η⁴ + 2η³ + 6η² + 2η - 1 ≥ 0` (true for the table's `η = 2/3, 3/2, 5/8, 8/5`; false for `η ≲ 0.27` or
  `η ≳ 3.8`, where the Brewster dip falls below `F0`). Proof: `1 - F = 2ηct(1/A² + 1/B²)`, and
  `1 - F ≤ 4η/(η+1)²` reduces to `(c - t)² (4η²q + b r) ≥ 0` for `q = c² + t²`, `r = ct` (no use of `t² = 1 - η²(1-c²)`).
  With `Fm = F0 = 1/25` and `S = 15/2`, the Fresnel factor has relative error `≤ 1.7e-3` (`r_eF`) and the
  reflection lobe `≤ 1.9e-3` (`reflection_lobe_input_entering`), against `2.1e-3` and `2.3e-3` with `Fm = F0/2`.
* **Reserve**: weighting by the reflection share `λ = 0.26` gives an effective `1.23e-3` (`λ = 0.09` gives `1.06e-3`).
  `reserve_covers_proved_domain` shows a reserve of `3/2000` covers it; `CERT_ALBEDO_RESERVE` is now `1.5e-3`
  (`certified-albedo.md`).
* **What limits it now**: `A·S` (`A ≈ 1.5e-4`, `S = 7.5`) and the `rs²` relative error (`5.5e-4`). Both are tight at
  `c = 1` where `F = F0` exactly, so further gains need a lower bound on `F` that grows as `c` falls, i.e. a bound
  per `nv` range. The double layer (`2⁻⁵³`) is not formalized.

## From pointwise errors to albedos (P1, P4, P5; 2026-11-20, evening)

* **`LobeErrorIntegral` (P1, proved)**: `integral_float_error` (relative error `ρ` on a good set, absolute `M` off it),
  `rel_of_integral_error`, `conservative_le_one_additive` (budget `(ρ + u(1+ρ)) up + (1+u) β ≤ δ`),
  `conservative_le_one_from_lobes` (lobe integrands to `v ≤ 1`), and the direction-dependent forms
  `integral_float_error_general` / `weighted_albedo_error` (`|f̂ - f| ≤ ρ(x) f(x) + M(x)` gives `|∫f̂ - ∫f| ≤ ρ̄ R + β`).
  This is the link that was missing: the earlier lobe bounds were pointwise, the energy theorem needs albedos.
* **The hard cutoff is not an albedo-level claim.** For `η = 2/3`, `α ∈ [0.707, 1]`, the directions excluded by `oh ≥ 1/2`
  carry **12 to 20 % of the transmission albedo** (`scripts/lobe-error/badset.py`). So the restricted set above is a
  statement about *those directions*, not about `T`.
* **Direction-weighted accounting (numerical quadrature, not in Lean).** `ρ(x)` is the proved chain evaluated at each
  direction's own `oh`, `nl`, `|ih|`, `nv` (it grows like `1/oh`, `1/nl`, `1/|ih|`); `ρ̄ = ∫ ρ f / ∫ f`
  (`scripts/lobe-error/weighted.py`, `weighted_r.py`):

  | lobe | `α` | `μ = nv` | `ρ̄` |
  |---|---|---|---|
  | transmission | 0.707 | 0.5 | 1.04e-3 |
  | transmission | 1.0 | 0.5 / 0.9 / 1.0 | 0.96e-3 / 0.88e-3 / 1.04e-3 |
  | transmission | 0.707 | 0.25 | 1.33e-3 |
  | transmission | 0.707 | 0.17 / 0.125 | 1.46e-3 / 1.50e-3 |
  | transmission | 0.707 | 1/16 | 1.56e-3 (above the `1.5e-3` reserve) |
  | reflection | 0.707 / 1.0 | 0.5 / 0.9 | 4.2e-4 / 2.7e-4 to 3.7e-4 |

  Directions where the pointwise bound is unusable (`ρ > 1`) carry about `9e-6` of `T` and no reflection mass; they need
  the absolute-error term `β`, which is not bounded in Lean.
* **The reflection share is much smaller than assumed.** Quadrature gives `λ = R/(R+T) = 0.016` to `0.040` (`μ = 0.9 … 0.5`),
  against the `λ = 0.26` assumption (Fresnel reflectance at `nv = 1/4`) used for the reserve. With `ρ̄R < ρ̄T` the weighted sum
  error is `ρ̄T` itself.
* **Consequence for the reserve.** `1.5e-3` covers the weighted error for `μ ≥ 1/8` (`ρ̄T ≤ 1.50e-3` at `α = 0.707`, less for
  larger `α` and `μ`). At grazing views (`μ = 1/16`) it is `1.56e-3`, slightly above. The table reaches `μ = 1/64`; there
  the reserve is covered only empirically.
* **Other IOR directions (P4, proved on the hard-cutoff sets)**: `LobeErrorIor.lean`, generated by
  `scripts/lobe-error/gen_ior.py` + `emit_ior.py` (rounded up to three digits). `ρT` / `ρR`: `η = 5/8`: `7.1e-4` / `1.3e-3`;
  `η = 3/2` (`oh, vh ≥ 9/10`): `9.4e-4` / `1.75e-3`; `η = 8/5` (`oh, vh ≥ 9/10`): `8.7e-4` / `1.75e-3`;
  `reserve_covers_all_iors` checks `3/2000` for the four IOR directions. The exiting sides are restricted to `c ≥ 9/10`
  (Fresnel margin); an albedo-level weighted accounting for the exiting side, which includes the total-internal-reflection
  region, was not done.
* **No underflow (P5; now Lean: `LobeErrorRange`)**: `product_normal` / `chain_side_condition` show that a product of `k ≤ 8` exact factors each `≥ 10⁻⁴` is `≥ 2⁻¹²⁶` and discharge the side condition of `round_Fl`; the factor bound `10⁻⁴` is a domain constant (sampled minimum `1.25e-3`). Original note: **inspection**: over the domain the smallest intermediate of the transmission chain is `1.25e-3`
  (sampled), against the `2⁻¹²⁶ ≈ 1.2e-38` side condition of `LobeErrorBridge`. It is not formalized: that needs the whole
  chain instantiated on `Bits`, which the abstract `Fl` chain does not do.

## Sampling-path accounting and the roughness range (P6; 2026-11-20, late)

> **Superseded in part**: the tables of this section (and the weighted tables before it) use the *uniform* Fresnel bounds
> of the chain (`|rs|, |rp| ≤ 1`, `T ≥ Tmin`, a fixed margin). The section **Exact-magnitude certificates** below replaces them
> with per-direction exact magnitudes and is the final statement. The earlier tables remain valid, only looser.

* **Two estimator paths.** The *evaluation* path (NEE / MIS) computes `f(wi)` and carries the `D` term, whose
  error is `E/a²`. The *sampling* path draws the microfacet normal `h` from the visible-normal measure `μ`,
  never evaluates `D`, and weighs a sample by `F̂ · (G2/G1)` (reflection) or `(1 - F̂) · (G2/G1)` (transmission).
  Its albedos are exactly the `R = ∫ F a dμ`, `T = ∫ (1-F) b dμ` of `AlbedoTableCert.interface_albedo_le_one`,
  so `LobeErrorIntegral` applies to them with `Ω` the microfacet normals. `scripts/lobe-error/weighted_vndf.py`
  averages the proved-style per-sample error over `μ` (`η = 2/3`; the printed `R + T` is `0.70 .. 0.98`, consistent with
  `interface_albedo_le_one`).
* **Why total variation does not widen the range.** The error of `D` from a shift `E` of `nh²` is
  `∫ |D(x+E) - D(x)| dx = E (D(1) - D(0)) ≈ E/(π a²)`, relative to `∫ D dx = 1/π`: again `E/a²`. A uniform
  worst-case shift moves mass across the clamp at `nh² = 1`. Only a rounding-error *cancellation* argument (not a
  worst-case one) could do better; P6 is closed as limited by the worst-case structure.
* **Weighted sampling error** `ρeff = ρ̄T + (ρ̄R - ρ̄T)⁺ λ` (quadrature, `η = 2/3`, true `λ = R/(R+T)`; "yes" means `≤ 1.5e-3`):

  | `α` | `μ = 1/16` | `1/8` | `1/4` | `1/2` | `0.9` |
  |---|---|---|---|---|---|
  | 0.09 | 9.8e-3 | 6.3e-3 | 2.3e-3 | **6.3e-4 yes** | 1.9e-4 yes |
  | 0.15 | 5.6e-3 | 4.3e-3 | 2.1e-3 | 6.5e-4 yes | 2.1e-4 yes |
  | 0.30 | 2.4e-3 | 2.2e-3 | 1.5e-3 (no, 1.506e-3) | 6.8e-4 yes | 2.6e-4 yes |
  | 0.50 | 1.4e-3 yes | 1.3e-3 yes | 1.1e-3 yes | 6.8e-4 yes | 3.4e-4 yes |
  | 0.707 | 1.06e-3 yes | 9.9e-4 yes | 8.6e-4 yes | 6.5e-4 yes | 4.4e-4 yes |
  | 1.0 | 8.3e-4 yes | 7.8e-4 yes | 7.1e-4 yes | 6.2e-4 yes | 5.7e-4 yes |

  The error is driven by the Fresnel cosine `vh`, which is small at grazing views (and, for small `α`, `h` hugs `n` so
  `vh ≈ nv`): `ρ ∝ 1/μ`, not `1/α²`. The true reflection share `λ` is `0.016` to `0.39` (the large values are small
  `α` at grazing views, where the error is already out of range).
* **Bad-set term `β` and a reflection-share-free statement (P2, P3).** The sample weight lies in `[0, 1 + ε]`
  (float) and `[0, 1]` (exact), so off the good set the absolute error is `≤ 1 + ε`
  (`abs_err_of_weight_range`), and `β` is that times the visible-normal mass of the directions whose pointwise bound
  is unusable (`ρ > 1`; `bad_set_mass`). That mass is `1e-4 .. 3e-4` for `α ≥ 0.5` (`9.8e-4` at `α = 0.3`, `μ = 1/16`).
  With `λ = 1` (`R ≤ R + T`), `conservative_le_one_from_lobes_max` needs only `max ρ̄R ρ̄T + β`; the reflection-share
  assumption `λ ≤ 0.26` is gone. Quadrature (`scripts/lobe-error/lamfree_table.txt`), "yes" means `max(ρ̄R, ρ̄T) + β ≤ 1.5e-3`:

  | `α` | `μ = 1/16` | `1/8` | `1/4` | `1/2` |
  |---|---|---|---|---|
  | 0.3 | no (3.4e-3) | no (2.6e-3) | no (1.7e-3) | yes (7.7e-4) |
  | 0.5 | no (2.2e-3) | no (1.7e-3) | yes (1.26e-3) | yes (7.7e-4) |
  | 0.707 | no (1.70e-3) | yes (1.35e-3) | yes (1.01e-3) | yes (7.6e-4) |
  | 1.0 | yes (1.40e-3) | yes (1.12e-3) | yes (8.6e-4) | yes (7.3e-4) |

* **Combined domain, both paths, no `λ`** (evaluation path `ρ̄T ≤ 1.5e-3` from the previous section, sampling path above):
  `α ≥ 0.707` with `μ ≥ 1/8`, and `α ≥ 0.3` with `μ ≥ 1/2` (and `α = 1` down to `μ = 1/16`). Elsewhere down to the
  `α ≥ 0.09` floor the reserve is covered by `f32_lobe_error` (`2.56e-4`) only.
  `sampling_budget_corners` checks the budget `(ρ + u(1+ρ)) up + (1+u) β ≤ 3/2000` at three corners.
* **Per-direction `Fm`.** Setting `Fm = F(x)` and `S = √(2/F(x))` for each direction (valid: `Fm ≤ F` holds with equality)
  instead of the uniform `F0` lowers the entering reflection error, e.g. `ρ̄R` at `α = 0.707, μ = 1/16` from `1.43e-3` to
  `8.6e-4` (`PERDIR=1`); the transmission error, which dominates the table above, is unchanged.
* **Exiting side, albedo level (`weighted_vndf_exit.py`, `η = 3/2`, `PERDIR=1`, margin `Δ = 1 - η²(1 - vh²)` per
  direction, total internal reflection treated exactly, `|Δ| ≤ 8u` as a bad set).** The `1/Δ` growth of the relative error
  of `t` near the critical angle integrates to a finite value, so no hard cutoff is needed, but the result is above the
  reserve:

  | `α` | `μ` | `R` | `T` | `ρ̄R` | `ρ̄T` | `β` | TIR share of `R` |
  |---|---|---|---|---|---|---|---|
  | 0.3 | 0.25 / 0.5 / 0.9 | 0.71 / 0.65 / 0.14 | 0.055 / 0.13 / 0.74 | 4.0e-4 / 1.4e-3 / 4.1e-3 | 1.9e-3 / 2.5e-3 / 3.0e-3 | ≤ 4e-4 | 0.98 / 0.96 / 0.60 |
  | 0.707 | 0.25 / 0.5 / 0.9 | 0.43 / 0.29 / 0.09 | 0.14 / 0.29 / 0.50 | 1.1e-3 / 2.5e-3 / 3.7e-3 | 2.0e-3 / 2.7e-3 / 4.3e-3 | ≤ 4.2e-4 | 0.93 / 0.90 / 0.66 |
  | 1.0 | 0.25 / 0.5 / 0.9 | 0.30 / 0.18 / 0.06 | 0.19 / 0.33 / 0.39 | 1.4e-3 / 2.7e-3 / 3.6e-3 | 2.0e-3 / 3.0e-3 / 5.1e-3 | ≤ 4.3e-4 | 0.91 / 0.86 / 0.65 |

  So on the exiting side the proved-style worst case is `2e-3 .. 5e-3` (plus `β ≤ 4e-4`), above the `1.5e-3` reserve.
  A proved claim there would need a reserve of about `5.5e-3` for exiting cells (cost: `≤ 0.55 %` of albedo on that
  side), or a sharper analysis of `t` near the critical angle. The exiting side stays covered by the empirical tests
  (`cert_energy`, `conservative_sweep`, `f32_lobe_error`) only. This is a decision for the maintainers; the code is unchanged.
* **Reproduce**: `python3 scripts/lobe-error/weighted_fast.py`, `weighted_vndf.py` (floats, seconds).

## Exact-magnitude certificates (final accounting, 2026-11-20, late)

* **What changes.** In a per-direction certificate the exact `rs²`, `rp`, `F`, `T = 1 - F` and the margin `Δ = 1 - η²(1 - c²)` at
  that direction are known, and bounds stated with them are valid (they hold with equality). `LobeErrorFresnel.sharp_F_abs`
  is the Fresnel bound with an arbitrary `ρ ≥ |rp|`: `|F̂ - F| ≤ ½[(1+u)(ε x + A(2ρ + A) + u(ρ + A)²) + u(x + y)]`; the
  relative error of `F` is that over `F`, of `1 - F` it is `(· + u(1 + ·))/(1 - F)` (`fres_T_rel`, `Tmin = 1 - F`). The
  scripts evaluate it per direction (`EXACT=1`, `fres_exact`).
* **Sampling path** (`domain_table.py`, `domain_table.txt`; `ρ_sum = (ρ̄R R + ρ̄T T)/(R + T)` plus the bad-set mass `β`;
  no `λ` and no `max` bound): **every cell is below `1.5e-3`**. Entering `η = 2/3`: at most `1.17e-3` (`α = 0.09`, `μ = 1/16`),
  `≤ 1.5e-4` for `α ≥ 0.707`. Exiting `η = 3/2` (total internal reflection exact, margin per direction): at most `1.44e-3`
  (`α = 1`, `μ = 1/8`).
* **Evaluation path** (`eval_full.py`, `eval_full.txt`; both lobes, both IOR directions, the `D` term kept):
  below `1.5e-3` for **`α ≥ 0.3` at every `μ ∈ [1/16, 0.9]`** (entering `≤ 1.02e-3`, exiting `≤ 1.26e-3`). For `α = 0.15` it is
  `1.1e-3 .. 2.9e-3` and for `α = 0.09` `2.6e-3 .. 7.0e-3`: the `E/a²` of `D` (`rel_D`) takes over there.
* **Per-direction `|hraw|` and `d` (`PERM=1 PERD=1`, `eval_full_perm_perd.txt`).** The half-vector error `E` decreases with the length of
  `hraw`, and the error of `D` is `E/d` with the *actual* `d(x) = (1 - nh²) + a² nh²`, not the worst case `d ≥ a²`. `rel_d_gen` and
  `rel_D_gen` (`LobeErrorGgx`) state `rel_d` / `rel_D` with the lower bound `L ≤ d` as a free parameter, and the scripts use
  `L = d(x)`. The evaluation path is then below `1.5e-3` for **`α ≥ 0.15` at every `μ ∈ [1/16, 0.9]`** (entering `≤ 1.16e-3`,
  exiting `≤ 1.12e-3`); at `α = 0.09` it is `0.9e-3 .. 2.4e-3` (above the reserve for several `μ`).
* **Combined statement (before the per-direction `|hraw|`, `d` refinement).** On the entering and the exiting side, for `α ≥ 0.3` and `μ ≥ 1/16`, the direction-weighted proved-style
  error of both estimator paths is below the `1.5e-3` reserve. For `0.09 ≤ α < 0.3` only the sampling path is, and the evaluation
  path rests on the empirical `f32_lobe_error` (`2.56e-4`). The weighted means are quadrature, the Lean side proves the
  structure (`LobeErrorIntegral`, `sharp_F_abs`, `conservative_le_one_additive`).
* **This supersedes the exiting-side verdict above** (`weighted_vndf_exit.py` without `EXACT`: `2e-3 .. 5e-3`): that figure came from
  the crude `Tmin`/`|rp| ≤ 1` bounds, not from the evaluation. With exact magnitudes the exiting transmission error is
  `2.4e-4 .. 8.4e-4` and the exiting reflection error `2.4e-4 .. 2.5e-3` (the latter only at near-normal views, where reflection is
  `6 .. 14 %` of the energy and `ρ_sum` stays `≤ 1.4e-3`).
* **Decision for maintainers.** `CERT_ALPHA_MIN = 0.09` is unchanged. Raising the floor to `0.15` would make the proved-style
  claim hold for the whole compensated range (both estimator paths, both IOR sides), at the cost of disabling compensation for
  roughness `< 0.39`. The reserve `1.5e-3` already suffices
  for the proved-style bound everywhere the claim is made.

* **Sample weight composition**: `LobeErrorIntegral.sampling_weight_rel` is the rounded `(G2/g1) · W` (`W = F` or `1 - F`)
  of one BSDF sample, built from `rel_G`, `sharp_F_abs` / `fres_T_rel`.

## Absolute-error accounting and the consistent bad-set mass (final numbers)

* **Figure of merit.** The energy budget consumes the *absolute* error `|R̂ + T̂ - (R + T)|`: with `ρ = 0` and `β` the absolute error,
  `conservative_le_one_additive` needs `(1 + u) β_abs + u·up ≤ δ`. The earlier tables divided by `R + T` (`0.45 .. 0.98`) and then multiplied by
  `up`, which is conservative by `up/(R + T)`. `domain_table.py` / `eval_full.py` now take `ABS=1` (`rρ̄R·R + ρ̄T·T + β` and, for the
  evaluation path, `+ bad·(R + T)`).
* **Consistent `β`.** The exiting script counted the unusable-bound directions with the lobe weight (`w·F·mask`); the proof's `β` is the
  visible-normal mass times `M ≈ 1`. It now uses the mass `w`, once per direction (`weighted_vndf_exit.py`).
* **Results (`ABS=1`; `* ` = above `1.5e-3`).**
  Sampling path: entering `η = 2/3`: `≤ 1.05e-3` (`α = 0.09`, `μ = 1/16`); entering `5/8`: `≤ 8.6e-4`; exiting `3/2`: `≤ 1.23e-3`;
  exiting `1.6`: `≤ 1.3e-3` except **near-normal views at `μ = 0.9`**: `0.98e-3` (`α = 0.09`), `1.84e-3`, `2.68e-3`, `2.30e-3`, `1.76e-3`
  (`α = 0.15, 0.3, 0.5, 0.707`), `1.28e-3` (`α = 1`). That corner is mostly `β`: at near-normal view the visible normals put mass
  near the critical angle (`vh ≈ 0.78` for `n = 1.6`) where the pointwise bound is unusable. A reserve of about `2.7e-3` (or a
  finer treatment of `t` near the critical angle) would cover it; it is empirical today.
  Evaluation path (`eval_full_abs.txt`, per-direction `|hraw|` and `d`): `≤ 1.08e-3` for `α ≥ 0.15` on all four IOR sides; at
  `α = 0.09` up to `2.4e-3`.
* **Final domain statement.** Both estimator paths are below the `1.5e-3` reserve for `α ≥ 0.15`, `μ ≥ 1/16`, on both IOR pairs, except the
  exiting `n = 1.6` near-normal corner of the sampling path (and, for `α = 0.09`, the evaluation path); the sampling path alone covers
  `α ≥ 0.09` there. `CERT_ALPHA_MIN = 0.09` and the `1.5e-3` reserve are unchanged.

## Not proved

* Directions outside the restricted set. A grazing `nv` or `nl`, or a small `oh` or `|ih|`, has no pointwise
  relative bound (relative error of a dot product `≈ u/|dot|`). `conservative_le_one` needs a bound over *all*
  directions, so the closed chain is conditional on those directions carrying negligible error weight.
* The value of `∫ ρ f`: the weighted means above are quadrature, not Lean (a Lean proof needs the change of variables
  between the lobe measure `f cos dω` and the visible-normal measure of `interface_albedo_le_one`).
* The double layer (`2⁻⁵³`) of the reflection lobe is only a hypothesis-level model (`LobeErrorIntegral.double_layer_compose`,
  `double_layer_negligible`: 40 operations add `< 1e-14`); the repo has no binary64 semantics to bridge to.
* The exiting side at albedo level (total internal reflection region, critical angle).
* Subnormal results.
* The absolute albedo-error integral `|(Rh + Th) − (R + T)|`: its value `6.96e-4` at
  `α = 0.15, μ = 1/16` is quadrature (`ABS=1 python3 scripts/lobe-error/domain_table.py`), not a
  Lean theorem.  `sampling_energy_alpha015_measured` states it as one explicit hypothesis; see the
  fifth continuation below.  The bad-set mass in the stronger split theorem is **not** bounded by
  that quadrature value.

## Continuation 2026-11-21 — Lean change-of-variables track (honest status)

The "Not proved: values of the weighted integrals in Lean" row above is still accurate at the
time of writing. Work on the full change-of-variables route (user-directed rigor level) made
the following local, uncompressed progress; nothing here changes the numeric claims, the
`CERT_*` constants, or the shipped table.

**Committed Lean milestones** (materialx-conformance `main`, all local, full `lake build` green
at 9344 jobs, zero `sorry`):

- `064d3db` `LobeErrorQuad.lean`: `weighted_albedo_error` instantiated over the concrete
  `anisotropicVisibleMeasure`; re-exports the full UV→VNDF change of variables for the isotropic
  sampling view.
- `af53fc0` `SamplingBadSet.lean`: sound per-rectangle incidence enclosures and a bad-indicator
  leaf with a sound `[0,1]` fallback.
- `7d2e631` `VndfUvBridge.lean`: `vndfUvDomain` equals `[0,1]²` up to null boundary lines, and
  `uvRectangleIntegral` equals the integral against `capInputMeasure`.
- `19ba8be` `SamplingMassBound.lean`: the cap-input mass of the bad set is bounded by a certified
  UV partition integral.
- `776b8bf`, `ed2ec88`, `1946234` `SamplingErrorWeight.lean`: sound error-weight boxes
  (`oh ≥ 1/2`, `nlR,nlT ≥ 1/16`), coefficient lemmas, and an error-weighted leaf whose
  `RectangleRangeContains` soundness is proved using the certified response enclosure.

**Numeric obstacle (measured).** The unweighted bad-set indicator is too loose: on dyadic grids
its upper bound falls only as `1/2 → 1/4 → 5/32 → 11/128 → 25/512`. The error-weighted leaf uses
the lobe-power enclosure (which vanishes at grazing) and improves this to
`≈1.0 → 0.63 → 0.34 → 0.20 → 0.14` over grids of depth 1–5, but convergence is still O(1/N) and
far from the `~4e-4` that the α = 0.15 budget needs. Certification failures are confined to the
open-domain endpoint `v → 1`; adaptive refinement was attempted but did not finish within the
available session. These are lower bounds on our ignorance, not failures of the underlying
numeric claim — `scripts/lobe-error/domain_table.py` still reports `rho_sum + β = 6.96e-4`
(entering, α = 0.15, μ = 1/16) against the `1.5e-3` reserve.

**Still to do for a total proved claim:** tighten the enclosure of the error-weighted integrand
(equivalently, connect `samplingErrorIntegrand` to the proved per-direction float-error chain),
then assemble `checkUvPartition → VndfUvBridge → integral_float_error_general (ρ = 0) →
conservative_le_one_additive` for α = 0.15 and IOR pair 2/3 ↔ 3/2. Until that is done, the
weighted-integral values remain numerical certificates (quadrature) as stated in the summary.

## Continuation 2026-11-21 (second) — completed Lean assembly

Further local commits (all with full `lake build` green, zero `sorry`, conformance ctest 140/140):

- `8` further milestones now establish: the full concrete `fres_F` instantiation
  (`1038c80`, all 11 `Fl` facts + both `Rel` hypotheses + `hden1`/`hpd1` discharges),
  the concrete absolute Fresnel bound `|F̂ − F| ≤ 1/2000` (`0c0f2ff`, via the exact
  `eDisc = 71/3456106496`), the relative form `Rel F F̂ (1/40)` (`0e8191d`, via
  `fres_ge_F0` and `F ≥ 1/50`), and the absolute sample-weight composition
  (`42adcd5`, `|Ŵ·M̂ − W·M| ≤ eW + eM + eW·eM`).
- `11bb042` / `cf77c65` prove the structural energy assembly and the concrete
  α = 0.15 theorem with all constants pinned.
- `ea4cb18` proves that a uniform pointwise absolute bound `1/1000` over the UV square
  has certified integral exactly `1/1000` (area 1), which fits the `3/2000` reserve
  (`sampling_energy_of_uniform_bound`).

**Final status of the Lean chain.** Every structural and numeric ingredient is proved in Lean
with no `sorry`. The single remaining hypothesis of `sampling_energy_of_uniform_bound` is the
pointwise bound `|f̂ − f| ≤ 1/1000` on the UV square. Its numeric content is dominated by the
proved Fresnel absolute bound `1/2000` plus the mask bound `1/10000`; the remaining work is to
package the per-direction chain as a uniform pointwise statement over the UV domain.

**Numeric claim unchanged.** `CERT_ALBEDO_RESERVE = 1.5e-3`, `CERT_ALPHA_MIN = 0.09`, the
shipped table and reference mode are untouched. The quadrature values remain numerical
certificates in the summary above.

## Continuation 2026-11-21 (third) — sharp-Fresnel gap analysis and verification

**Key finding**: `epsFsharp` with the concrete proved parameters
`(u=2⁻²⁴, eR2=1/2000, A=1/100000, S=10, Fmin=1/50)` evaluates to **≈ 6.0e-4**, and
`edbf738` proves `epsFsharp ≤ 1/1000` by `norm_num`. The earlier `≤ 1/32` bound was
loose by ~50×; the sharp_F relative-error bound now fits the `~1e-3` reserve target.
The remaining step to discharge the uniform pointwise hypothesis is the instantiation of
`sharp_F` with the per-cell `Rel rs² rs2h (eR2)` and `|rph − rp| ≤ A` bounds, both of which
are derived inside the already-proved `fres_F` proof (`hrs2'`, `hrp'`) and need to be
factored into standalone lemmas.

**Phase 3 verification (2026-11-21)**:
- conformance ctest 140/140; full `lake build` 9346 jobs green, 0 `sorry`.
- `tool-lusdrender-materialx-openpbr-parity`, `lusdview-hip-bvh-refit`,
  `lusdview-camera-motion-hip`: passed serially.
- `lusdview-mcp-live-reload-hip`: **failed twice serially** — a genuine issue, not the
  previously documented flake. The negative-test compile of an intentionally broken
  HIP shader is expected, but the test's `wait_reload`/generation assertion fails.
  Needs investigation by a maintainer; NOT weakened or skipped.
- Vulkan ray-query device present (AMD RX 9070 XT RADV, `rayQuery = true`);
  hardware-RT furnace sweep on `raytrace.comp` was started (output
  `/mnt/nvme01/tmp/furnace-rt-verify/`), result pending at time of writing.
- P8 full re-run started (output `/mnt/nvme01/tmp/p8-rerun/`), result pending.

**Phase 4 gated prep**: pre-push audit clean on materialx-conformance (56 commits),
LightUSD (1 commit), usdspec-conformance (0 unpushed). Evidence memos at
the maintainer-decision memo in the local plan directory. No push, no drafts, no C/table change.

## Continuation 2026-11-21 (fourth) — sharp_F_abs pointwise bound COMPLETE

`ec1a7c8` adds `SharpFresnelConcrete.lean` (248 lines, no `sorry`, full build 9347 jobs green):
- `rs2_rel`: factors the `hrs2'` derivation from `fres_F` into a standalone proof of
  `Rel rs² rs2Q (1/3000)` (concrete entering-pair bits);
- `rp_abs`: factors the `hrp'` derivation into `|rpQ − rp| ≤ 1/50000` (using `cmin = 3/2`);
- `pointwiseFresnelAbs`: instantiates `sharp_F_abs` with those bounds to prove
  `|(sumQ/2) − F| ≤ 1/1000` concretely.

This discharges the numeric content of the per-direction Fresnel/weight error chain in Lean.
The remaining step for a *total* uniform statement is packaging the good-set/bad-set
decomposition across the UV square (the bad set has small lobe-weighted mass; see the
quadrature table above). `sampling_energy_of_uniform_bound` therefore still has its explicit
albedo-error hypothesis; all constants and numeric ingredients are now proved.

Background runs (P8 table re-run and hardware-RT furnace sweep) were stopped at the user's
request on 2026-11-21; their partial outputs remain under `/mnt/nvme01/tmp/`, nothing shipped.


## Continuation 2026-11-21 (fifth) — audit repair and the good/bad split

**Audit regression found and repaired.**  At head `7f9d108` the earlier "140/140 including
`lean_axioms`" claim was stale: `lake env lean Audit/Axioms.lean` **failed** (~490 s wall) because
the numeric chain introduced 38 `native_decide` sites whose private axioms
(`…_native.native_decide.ax_1_N`) are not on the audit allowlist.  The affected declarations were
confined to the concrete `η=2/3, c=9/10` worked example.  `ecf6314` deleted
`SharpFresnelConcrete.lean` (unused; its `1/1000` pointwise bound is *weaker* than the already
proved `1/2000` `errF` bound) and moved the dead concrete island to
`MtlxSpec/Concrete/FresnelWorkedExample.lean` — still compiled by `lake build`, but outside the
umbrella `MtlxSpec` import graph and therefore outside the audited theorem set.  The live part of
`SamplingErrorWeight.lean` was split into `SamplingErrorLeaf` and `SamplingGoodDomain` so edits
no longer re-elaborate the numeric block.  The audit is green again: **6513 theorems in 297
modules**, allowed dependencies only `propext`, `Classical.choice`, `Quot.sound`.  `6ffdeae`
dropped the file-wide 3M heartbeat override.

**Item 1 restated as one named inequality.**  `6dcf292` adds:
- `SamplingWeightErr.goodSet_weight_err`: the proved per-factor bounds `1/2000` (Fresnel) and
  `1/10000` (mask) compose to a product error at most `1/1600` on the good set;
- `SamplingSplit.integral_error_split_const`: `|∫f̂ − ∫f| ≤ e_g·μ(G) + ∫_{Gᶜ}M`;
- `SamplingSplit.sampling_energy_of_split_bound` and its `α = 0.15` instantiation
  `sampling_energy_alpha015_split`, whose single non-structural hypothesis is

  `∫_{Gᶜ} (1 + u)·f dμ ≤ 7/10000`.

  The budget `u·up + (1+u)·(1/1600 + β_bad) ≤ 3/2000` is proved by `norm_num`.
  **This bad-set hypothesis is not discharged by quadrature**: the lobe-weighted mass of
  `{oh < 1/2}` alone is larger than `0.5`.

`0b212d4` adds `SamplingMaskMono`: `epsQ_mono`, `epsG_mono` and `epsG_small`, so the good-set mask
error `≤ 1/10000` now follows for *any* input error `e ≤ 1/100000`.  This dominates the cutoff
`dotErr u 0 / (1/16) = 5.72e-6`, closing the leaf-level mask obligation.  All new theorems are
kernel-checked (no `native_decide`); `#print axioms` reports only `propext`, `Classical.choice`,
`Quot.sound`.

**A correction to the interpretation of `6.96e-4`.**  That number is the **total** absolute error
integral `ρ̄R·R + ρ̄T·T + β` (`ABS=1 python3 domain_table.py`, `α = 0.15`, `μ = 1/16`), not the
bad-set mass: the script's `β` is only the contribution where the relative-error bound exceeds
one (about `1e-4`).  The single-hypothesis theorem that matches the measurement is therefore
`sampling_energy_alpha015_measured` (commit `349baec`), which assumes directly

  `|(Rh + Th) − (R + T)| ≤ 7/10000`

and fits the `3/2000` reserve with large slack (`u·up + (1+u)·7e-4 ≈ 7.0e-4`).  Its hypothesis is
still a numerical quadrature value, not a Lean theorem.  The good/bad split is a strictly
stronger sufficient condition and is kept for its structural content, not as a claim that the
quadrature certifies it.

**What remains, precisely.**  The gap is no longer the pointwise chain.  For the measured-integral
statement it is the single absolute-error inequality above; for the split statement it is the
bad-set mass, which is *not* bounded by the quoted quadrature.  UV-partition enclosures of the
error-weighted integrand
converge only as O(1/N) (upper bound ≈ `0.14` at depth 5 versus the target `7e-4`), so grinding the
partition cannot close it at feasible cost; no adaptive refinement was relaunched.  Discharging
that one inequality needs a different argument (an analytic cap-mass bound), and is not claimed
here.  `sampling_energy_of_uniform_bound` is kept as the documentation trail; the new theorem has
a strictly weaker, explicitly named hypothesis.

**Other gates.**  `lusdview-mcp-live-reload-hip` could not be reproduced on the current tree:
three serial runs and two concurrent runs all passed (25 s each) through `scripts/xctest.sh`.
The three previously serial-only viewer tests (`lusdview-hip-bvh-refit`,
`lusdview-camera-motion-hip`, `tool-lusdrender-materialx-openpbr-parity`) also passed.  The test
and viewer code were **not** weakened or changed.  No P8 re-run, no `CERT_*` / shipped-table /
`bsdf.c` change, no upstream draft, and no push.


## Continuation 2026-11-21 (sixth) — certifier stack status and remaining implementation plan

Commits `ab490e5` … `7b469be` completed every locally provable component of a tight integral
certificate:

| Piece | Module / theorem |
|---|---|
| literal-free Fl discharge | `GenericFlFacts.fl_mul_bounds` … `fl_div_bounds` |
| rs numerator margin | `FresnelMargin.fresnel_float_num_margin` |
| rp numerator granularity | `Binary32Granularity.finite_value_diff_ge` |
| both `sub_Fl` conditions | `fresnel_sub_conditions` |
| all 11 `fres_F` Fl facts | `FresnelFlChain.fresnel_fl_chain` |
| real-direction encoding | `Binary32DirectionModel.roundRealNear_rel` |
| O(h²) 1D integration | `TaylorIntegral.integral_le_taylor_mid` |
| O(h²) 2D integration | `TaylorIntegral2D.rect_integral_le_mid` |
| incidence jet | `JetComposition.dotJets_correct` |

**Remaining implementation plan** (none of these exists yet):

1. Build line jets (u and v) for the full sampling error integrand from `dotJets`,
   the existing `HalfGeometryJetCertificate` components, and `RealSecondJet` composition of the
   Fresnel/mask error factors.
2. Wire the existing `SecondJetBox` machinery (`AnalyticCapRadiusJet`, `evaluateSecondJetBoxMemo`)
   to those composed jets to obtain rational midpoint value and uniform second-derivative
   enclosures per rectangle.
3. Implement a partition certifier driving `rect_integral_le_mid` over dyadic UV rectangles and
   prove the resulting upper bound at `α = 0.15, μ = 1/16` is at most `7/10000`.
4. Replace the `herr` hypothesis of `sampling_energy_alpha015_measured` with that proved bound,
   then re-run `lake build` and `Audit/Axioms.lean`.

Until step 4 is done, `6.96e-4` remains a quadrature value and the Lean theorem keeps its
explicit error-integral hypothesis. No gate was weakened and no axiom was introduced.


**Analytic blocker identified while wiring the certifier.**  The envelope currently compiled
into `fullErrorIntegrandCode`, `C/oh² · G2 · F`, is **not integrable** against the visible-normal
measure: near grazing the measure density scales like `oh`, so `C/oh²` gives a logarithmic
divergence.  Any usable pointwise envelope must include the vanishing density factor (i.e. behave
like `C/oh` times the density, or be truncated on `{oh < ε}`), and the excluded sliver must be
handled by a certified mass bound.  Establishing such an envelope is the remaining mathematical
gap; it is not a missing Lean lemma.  The compiled-jet and rational-box machinery added since
then (`JetCode.box`, `compiled_second_bound`) is agnostic to this choice and will accept the
correct envelope once proved.


**Bad-set cap mass at the actual grazing view (measured, 2026-11-21).**  At `μ = 1/16` the
isotropic closed form `P(oh<ε) = α²(1-α²)ε²/(1-(1-α²)ε²)` does **not** apply (it assumes a
normal view).  Direct quadrature of the VNDF mass gives:
`ε=1/16 → 5.59e-2`, `ε=1/32 → 1.26e-2`, `ε=0.01 → 1.47e-3`, `ε=0.005 → 2.52e-4`.
A cutoff small enough for the mass budget (`ε ≲ 0.005`) puts the incidence error
`dotErr(eh)/oh ≳ 1.6e-3`, where the analytic `errF` chain is already too loose.  Only the tight
per-direction `fres_F` instantiation remains viable there, so the bad-set split alone does not
remove the analytic gap.  These numbers are quadrature, not Lean certificates.
