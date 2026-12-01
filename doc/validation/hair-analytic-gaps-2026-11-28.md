# Remaining analytic gaps (2026-11-28)

Two analytic inputs are not yet Lean theorems. Both are isolated, documented,
and covered by a 50-digit numerical certificate
(`scripts/check-hair-analytic-identities.py`). No axiom or `sorry` is used
anywhere in `HairSpec`.

## 1. Exact longitudinal `I₀` normalization

```
∫_{-1}^{1} exp(-s_i·s/v) I₀(c_i√(1−s²)/v) ds = 2 v sinh(1/v)
```

**Status: closed (2026-11-28).** The identity is the Bessel addition theorem
`∫_{-1}^1 e^{-as} I₀(b√(1−s²)) ds = 2 sinh(√(a²+b²))/√(a²+b²)` at
`a = s_i/v`, `b = c_i/v`. Mathlib 4.35 has only `Complex.besselJ`; there is no
real modified-Bessel `I₀`, no integral representation, and no surface measure
on `S²` to run the spherical-integral proof. The termwise route needs Wallis
integrals (`integral_sin_pow_even` exists) plus the addition identities.

**What is proved instead:** the integral representation
`I₀(z) = (1/2π)∫_{−π}^{π} e^{z cos θ} dθ` is now a Lean theorem
(`HairSpec/I0IntegralRepresentation.lean`, `integral_exp_cos_eq`), and the
normal-incidence (`a = 0`) addition case
`∫_{−1}^{1} I₀(b√(1−s²)) ds = 2 sinh b / b` is proved in
`HairSpec/I0AdditionZero.lean` (`integral_i0_zero`). Also proved: measurability,
the pointwise bounds `1 ≤ I₀(x) ≤ e^x`, the exact elementary lower bound
`2v sinh(s_i/v)/s_i`, the upper bounds `2e^{1/v+1/(4v²)}` and `2e^{2/v}`
(small-`v` improved), and the two-sided bracket
`longitudinal_kernel_integral_bracket`.

The remaining missing step for the addition identity is the spherical integral
`∫_{S²} e^{⟨v,u⟩} dσ(u) = 4π sinh|v|/|v|` (or an equivalent termwise
Bessel-addition argument); mathlib has no surface measure on `S²`.

### Simpler route for the general case (verified by hand)

For `F(a,b) = ∫_{−1}^{1} e^{−as} I₀(b√(1−s²)) ds`, integrate
`d/ds [√(1−s²) e^{−as} I₁(b√(1−s²))]` over `[−1,1]`.  With `w=√(1−s²)`,
`u=bw`, the Bessel recurrence `I₁'(u) = I₀(u) − I₁(u)/u` makes the `I₁` terms
cancel, and the boundary terms vanish because `w(±1)=0`:

```
0 = b F_a − a F_b,   i.e.   a F_b = b F_a.
```

Thus `F` is constant on circles `a²+b² = c²`: for
`H(t) = F(c cos t, c sin t)`, `H'(t) = −b F_a + a F_b = 0`, so
`F(a,b) = F(c,0) = ∫_{−1}^{1} e^{−cs} ds = 2 sinh c / c`.

The Bessel ODE `I₀'' + I₀'/u = I₀` and the `I₁' = I₀ − I₁/u` recurrence are
proved in `HairSpec/I0BesselODE.lean`; the transform
`F(a,b)=∫e^{−as}I₀(b√(1−s²))`, its `a`/`b` derivatives, and the radial PDE
`a F_b = b F_a` (integral form) are proved in `HairSpec/I0AdditionF.lean`.
The one-dimensional radial argument
`H(t)=F(c cos t, c sin t) ⇒ H'=0` is now proved in `HairSpec/I0Addition.lean`
(`hasDerivAt_hairAddF_curve`, `hairAddF_circle`), giving the exact general
identity `hairAddF_eq_sqrt`:
`F(a,b) = 2 sinh √(a²+b²) / √(a²+b²)` for `√(a²+b²) > 0`.

The angle form used by `M_p` is `HairSpec/I0AdditionTheta.lean`
(`integral_cos_exp_sin_hairBesselI0`):
`∫_{−π/2}^{π/2} cos θ e^{−sᵢ sinθ/v} I₀(cᵢ cosθ/v) dθ = 2 v sinh(1/v)`
for `sᵢ² + cᵢ² = 1`.

**Important correction.** The plain (unweighted) integral
`∫_{−π/2}^{π/2} M_p dθ` is *not* 1 (numerically ≈ 1.51 at `v = 1`, `θᵢ = 0`);
the normalized quantity is the `cos θ`-weighted one. Accordingly
`hairLongitudinalDensity` now includes the `max 0 (cos θ)` solid-angle Jacobian,
so `HairLongitudinalNormalized` is no longer a hypothesis:
`hairLongitudinalNormalized q p (0 < hairSampleV q p)` constructs it, and
`hairConcreteEnergy_le_one` takes only `0 < hairSampleV q p`.

### Concrete remaining route (verified algebraically)

Termwise in `b²`, with
`S_k(a) = Σ_{m≥k} C(m,k) a^{2(m-k)}/(2m+1)!`, the coefficient identity is

```
J_k(a) = ∫_{-1}^1 e^{-as}(1−s²)^k ds = 4^k (k!)² · 2 S_k(a).
```

The recurrence `J_{k+1} = J_k − J_k''` is equivalent to
`4(k+1)² S_{k+1} = S_k − S_k''`, and the coefficient of `a^{2j}` is
`4(k+1)(k+j+1)·C(k+j,k)` on both sides (checked by hand). Rearranging the
double series then gives
`Σ_k (b²/4)^k/(k!)² J_k(a) = 2 Σ_m (a²+b²)^m/(2m+1)! = 2 sinh(c)/c`.
The missing formal step is the Fubini/rearrangement of the double power series
plus the factorial/binomial algebra — no new analysis, but a substantial
standalone formalization.

**Evidence:** worst relative residual `3.8e-50` over five parameter points at
50-digit quadrature.

## 2. Large-argument `log I₀` asymptotic error

```
|log I₀(z) − (z − ½log(2πz) + 1/(8z) + 1/(16z²))| ≤ 2e-3,   z ∈ [4, 400]
```

**Status: proved, progressively tightened; numerical residual still not proved.** `HairSpec/LogI0Asymptotic.lean` (≤10 for z ≥ 4) and
`HairSpec/LogI0Tight.lean` (≤8 for z ≥ 16)
proves the rigorous bound

```
|log I₀(z) − (z − ½log(2πz) + 1/(8z) + 1/(16z²))| ≤ 10,   z ≥ 4
```

(`log_hairBesselI0_asymptotic`) by an elementary mode argument:
`(z/2)^n/n!` peaks at `⌊z/2⌋`, Stirling bounds sandwich `m!`, and the
`⌊√m/2⌋` terms near the mode recover the `√z` factor. The constants in the
elementary proof are deliberately loose. The resulting unconditional
longitudinal-kernel relative bound is
`hairMp_log_error_unconditional` with factor `exp(10 + 1/128) − 1`.

The measured `1.902259e-3` (50-digit certificate, `z = 4`) remains the
practical sharp value used by the fast profile.

**Composition:** `HairSpec/FastLogError.lean` proves that a log error `ε₁`
gives relative longitudinal-kernel error `exp(ε₁+1/128) − 1`
(`hairMp_log_error_sinh`), so either the proved `ε₁ = 10` or the measured
`ε₁ = 1.9e-3` can be substituted.

## Closing the gaps

The exact `I₀` normalization (gap 1) is **closed**: the radial-PDE route gives
`hairAddF_eq_sqrt` (`verif/lean/HairSpec/I0Addition.lean`), its angle form
`integral_cos_exp_sin_hairBesselI0` (`I0AdditionTheta.lean`), and the
longitudinal normalization is now a theorem (`ConcreteEnergy.lean`). The
`log I₀` asymptotic (gap 2) has a rigorous, if loose, Lean proof; the measured
value is kept for the fast profile's error budget.

## 2026-11-30 update on the log-I0 residual

`HairSpec/LogI0UpperSharp.lean` sharpens the proved upper side to
`log I0(z) ≤ z − log(2πz)/2 + 1/2` for `z ≥ 16` (using `⌊z/2⌋ ≥ 7z/16` and a
Taylor lower bound `exp 1 ≥ 16/7`). The lower side still comes from
`LogI0Tight.lean` (`z − log z/2 − 6`), so the two-sided proved residual remains
well above the measured `≈1.9e-3`. A sharp two-sided proof would require a
formal Laplace/asymptotic-series argument (or a tight Stirling-series lower
bound) and is **not** achieved here; the measured value is not claimed as a
theorem. The fast profile's numeric error budget therefore still rests on the
numerical certificate, while all propagation lemmas remain proved.

## 2026-12-01 update — Laplace lower side closes most of the gap

`HairSpec/I0LaplaceLower.lean` proves, for `z ≥ 1`,

    log I₀(z) ≥ z − log(2πz)/2 − 1

from the integral representation and `cos θ ≥ 1 − θ²/2`, integrating the
constant `exp(z − 1/2)` over `[-1/√z, 1/√z]`. Together with
`LogI0UpperSharp` (upper `+1/2`) and a proved shift bound (`≤1`), it gives

    |log I₀(z) − (z − log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 2   (z ≥ 16),

a two-sided proved residual of 2 instead of the earlier 8. The remaining
`≈1.9e-3` measured residual is still **not** proved; a sharper Laplace/Riemann
sum or full asymptotic series would be needed. No fitted value is claimed as a
theorem.

## 2026-12-01 refinement

`HairSpec/I0LaplaceSharp.lean` proves `log(π/2) ≤ 1/2` (via a Taylor lower
bound on `exp(1/2)`) and sharpens the Laplace lower error from `1` to `3/4`.
With the proved upper `1/2` and small correction shift, the two-sided residual
at `z ≥ 16` is now **≤ 4/5**, improving on `≤ 2`. Reaching the measured
`≈1.9e-3` would need a multi-interval Gaussian lower sum plus a sharper upper
bound; still not proved and not claimed.

## 2026-12-01 — Gaussian two-sided residual `≤ 1/20`

`HairSpec/I0LaplaceGaussian.lean` replaces the single-rectangle Laplace bound
with Gaussian bounds on
`J(z) = √(z/(2π)) ∫_{−π}^{π} exp(−z(1−cos θ)) dθ`, so that
`log I₀(z) = z − log(2πz)/2 + log J(z)`.

* **Lower side (`99/100 ≤ J`).** `1 − cos θ ≤ θ²/2` gives
  `∫ ≥ ∫_{−π}^{π} exp(−(z/2)θ²) dθ`; the finite Gaussian integral plus the
  linear tail `∫_{π}^{∞} exp(−bπθ) dθ` is bounded below by
  `√(π/b) − (2/(bπ))exp(−bπ²) ≥ (99/100)√(2π/z)`, and `log(99/100) ≥ −1/20`.
* **Upper side (`J ≤ 21/20`).** With `c = 11/24`:
  `1 − cos x ≥ (11/24)x²` on `[−1,1]` and `1 − cos x ≥ 11/24` on `[1,π]`.
  Splitting the integral at `±1` and using evenness,
  `∫ ≤ √(π/(cz)) + 2(π−1)exp(−cz)`, hence
  `J ≤ √(12/11) + 2(π−1)√(z/(2π))exp(−11z/24) ≤ 1.045 + 1/200 = 21/20`
  (the tail term uses `√(z/(2π))exp(−cz) ≤ √(16/(2π))exp(−22/3)` via the
  factorization `z = 16 + w`, `√(1+w/16) ≤ 1+w/16`, and
  `exp(−cw) ≤ 1/(1+cw)`; the constants `√(16/(2π)) ≤ 8/5`,
  `exp(−22/3) ≤ 1/1400`, `2(π−1) ≤ 43/10` are proved with the decimal
  bounds `π > 3.14`, `π < 3.15`, `exp 1 > 2.7182818283` and
  `exp(1/3) ≥ 4/3`).

The resulting theorem is
`log_hairBesselI0_residual_gaussian`:

    |log I₀(z) − (z − log(2πz)/2)| ≤ 1/20      (z ≥ 16),

improving the previous two-sided `≤ 4/5` (`I0LaplaceSharp.lean`) and `≤ 2`
(`I0LaplaceLower.lean`). The measured `≈1.9e-3` residual is still not proved;
reaching it would need the `1/(8z) + 1/(16z²)` expansion terms with a
matching Gaussian or asymptotic-series argument. No fitted value is claimed
as a theorem.

## 2026-12-01 — `1/20` residual wired into the fast-kernel budget

`HairSpec/LogI0GaussianFast.lean` replaces the `ε₁ = 10` input of
`hairMp_log_error_unconditional` with the proved `ε₁ = 1/20`:

* `logI0_sub_asymptotic_gaussian` restates the residual in the orientation used
  by `hairMp_log_error_sinh`;
* `logI0_asymptotic_corrected_gaussian` adds the `1/(8z) + 1/(16z²)`
  corrections, bounding the residual by `1/20 + 1/(8z) + 1/(16z²)`;
* `hairMp_log_error_unconditional_gaussian` (plain asymptote) and
  `..._corrected` give the unconditional longitudinal-kernel relative error

```
exp(1/20 + 1/128) − 1 ≈ 5.95%      (z = cᵢcₒ/v ≥ 16, 1/v ≥ 4)
```

instead of `exp(10 + 1/128) − 1 ≈ 2.2e4`. Both are unconditional theorems; the
`≈1.9e-3` measured `log I₀` error is still not claimed.

## 2026-12-01 — residual `≤ 1/5` for `z ≥ 4`, `≤ 1/20` for `z ≥ 11`

`HairSpec/I0LaplaceGaussianMedium.lean` replaces the constant tail bound
`1 - cos x ≥ 11/24` on `[1, π]` (which only pays off for `z ≥ 16`) by a split
that is accurate for smaller `z`:

* on `[1, π/2]` use the tangent line at `x = 1`,
  `1 - cos x ≥ (1 - cos 1) + sin 1 (x - 1)` (valid because `sin` is increasing
  there), so the piece is `≤ exp(-z(1-cos 1))/(z sin 1)`;
* on `[π/2, π]` use `cos ≤ 0`, so the piece is `≤ (π/2) exp(-z)`.

The middle piece keeps the Gaussian bound `∫_{-1}^{1} ≤ √(π/(11z/24))`.
Hence, with `√(12/11) ≤ 209/200`,

```
J(z) ≤ 209/200 + 2·√(z/2π)·exp(-z(1-cos 1))/(z sin 1) + 2·√(z/2π)·(π/2)e^{-z}.
```

Evaluating the two tail terms with `z e^{-z} ≤ 4 e^{-4}` (resp. `≤ 11 e^{-11}`)
gives

* `J(z) ≤ 6/5` for `z ≥ 4`, so `|log I₀(z) - (z - log(2πz)/2)| ≤ 1/5`;
* `J(z) ≤ 21/20` for `z ≥ 11`, so the same residual is `≤ 1/20` — the `z ≥ 16`
  threshold of `I0LaplaceGaussian.lean` drops to `z ≥ 11`.

The lower side `J ≥ 99/100` now also holds for `z ≥ 4` (the numeric tail step
in `hairI0LaplaceJ_lower` was tightened: `√(z/2π) ≤ z/4` and
`exp(-zπ²/2) ≤ 1/40` for `z ≥ 4`). The `[4, 11)` range is therefore covered by
`≤ 1/5` instead of the previous `≤ 8`/`≤ 10`.

Closing the remaining factor of four (towards the measured `≈1.9e-3`) still
needs the quartic correction `1 - cos x = x²/2 - x⁴/24 ± …` together with the
`1/(8z) + 1/(16z²)` series terms; the leading `√(12/11) = 1.0445` floor of the
quadratic middle bound alone prevents `1/20` below `z ≈ 11`.

## 2026-12-01 — moments for the corrected expansion (partial item)

`HairSpec/I0LaplaceGaussianSharp.lean` proves the analytic ingredients needed to
pin the `1/(8z)` term of `log I₀`:

* `x^{2n} e^{-bx²} → 0` and `x^{2n+1} e^{-bx²} → 0` at `+∞`;
* the FTC recurrence
  `∫₀^∞ x^{2k} e^{-bx²} = ((2k-1)/(2b)) ∫₀^∞ x^{2k-2} e^{-bx²}`;
* the closed moments `∫₀^∞ x² e^{-bx²} = √(π/b)/(4b)`,
  `x⁴ → 3√(π/b)/(8b²)`, `x⁸ → 105√(π/b)/(32b⁴)`.

With the already-proved quartic bound `1 - cos θ ≥ θ²/2 - θ⁴/24` (valid on
`|θ| ≤ 2`, from `cos_le_one_sub_sq_div_two_add_pow_four`) these give the
pointwise expansion

```
exp(-z(1-cos θ)) ≤ exp(-zθ²/2) + (z/24) θ⁴ exp(-zθ²/2) + (1/2)(z/24)² θ⁸ exp(-zθ²/2 + zθ⁴/24)
```

for `|θ| ≤ 1`. Integrating against the Gaussian moments evaluates the first
correction exactly:

```
J(z) = 1 + 1/(8z) + O(1/z²)   (upper: second term ≤ 18√(12/11)/(121 z) ≈ 0.156/z;
                               lower: exact 1/(8z))
```

which would give the *corrected* residual
`|log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/100` at `z ≥ 16`
(projected here as upper ≈ `0.0097`; the proved upper is in fact ≈ `7.4e-4`, see the final section), and `≈ 1/1000` if the second-order
`(1/2)(z/24)²θ⁸` term is integrated as well (coefficient `≈ 0.135/z²`).

**Status: the moment layer is proved and committed; the assembly theorem is
not yet formalized.** The remaining work is purely bookkeeping over the
integrals: (i) the pointwise inequality above, (ii) the `∫₀¹ ≤ ∫_{Ioi 0}`
comparisons and the Gaussian tails `∫₁^∞ e^{-zθ²/2} ≤ (2/z)e^{-z/2}`,
`∫₁^∞ θ⁴e^{-zθ²/2} ≤ e^{-4}(4/z)e^{-z/4}`, and (iii) the final scaling by
`√(z/2π)`. The previously announced sharper constants (measured `1.9e-3` at
`z = 4`) still require the full asymptotic series and are not claimed.

## 2026-12-01 — plain residual `≤ 1/100` (from `1/20`)

`HairSpec/I0LaplaceGaussianSharp2.lean` implements the first half of the
corrected expansion and already tightens the *plain* residual:

* `one_sub_cos_ge_quartic`: `1 - cos θ ≥ θ²/2 - θ⁴/24` on `[-1,1]`;
* `exp_le_one_add_add_sq_mul_exp`: `e^u ≤ 1 + u + (u²/2)e^u` for `u ≥ 0`;
* pointwise `e^{-z(1-cos θ)} ≤ e^{-zθ²/2} + (z/24)θ⁴e^{-zθ²/2} + (1/2)(z/24)²θ⁸e^{-(11/24)zθ²}`,
  whose three integrals are evaluated with `gaussian_Ioi_form`,
  `gaussian_Ioi_pow4_form` and `gaussian_Ioi_pow8_form`;
* `hairI0LaplaceJ_middle_upper`: the middle piece is
  `≤ √(2π/z)(1 + 1/(8z) + 1/(5z²))` after scaling;
* `hairI0LaplaceJ_tail_le`: the `[1,π]` tails are `≤ 1/5000`;
* `hairI0LaplaceJ_lower_cheap`: `J ≥ 1 - 1/4000`;
* `log_hairBesselI0_residual_gaussian_tight`:
  `|log I₀(z) - (z - log(2πz)/2)| ≤ 1/100` for `z ≥ 16`
  (previously `1/20`).

The corrected form `|log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ ε`
still needs the `θ⁴` term in the *lower* bound (`∫_{|θ|≤1} θ⁴ e^{-zθ²/2}` with
the `1/(8z)` coefficient and the truncated-Gaussian tails `T₁`, `T₄`); the
pieces `integral_Ioi_one_exp_le` and `integral_Ioi_one_pow4_le` for those tails
are proved, and the expected constants give `ε ≈ 1/1500`…`1/1000` at `z ≥ 16`.

## Corrected residual `≤ 1/1000` (proved, 2026-12-01)

`log_hairBesselI0_residual_gaussian_corrected` (z ≥ 16):

    |log I₀(z) - (z - log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/1000.

New in `I0LaplaceGaussianSharp2.lean`:

* **Direction of the `θ⁴` bound.** A *lower* bound on `J` needs an *upper* bound
  on `1 - cos`, i.e. `cos x ≥ 1 - x²/2 + x⁴/24 - x⁶/720` (the earlier quartic
  `1 - cos ≥ x²/2 - x⁴/24` is the wrong direction and only helps the upper
  bound). Proved by the derivative chain `sin ≤ x - x³/6 + x⁵/120`
  (`sin_le_quintic`) → `cos_ge_sextic` → `one_sub_cos_le_sextic`, via the helper
  `nonneg_of_deriv_Icc`.
* The `x⁶` term is bounded by `x⁶ ≤ (x⁴ + x⁸)/2`, so only the existing `x⁴` and
  `x⁸` Gaussian moments are used (`gaussian_Ioi_pow8_form'`). The integrand is
  `g + (59z/1440) x⁴ g - (z/1440) x⁸ g`.
* `hairI0LaplaceJ_lower_sharp`: `1 + 1/(8z) - 1/1500 ≤ J` for z ≥ 16.
  Error budget at z = 16: tails `1/7000 + 1/5500`, lost `x⁴` mass `1/(480z) ≤ 1/7680`,
  `x⁸` moment `7/(96z³) ≤ 1/56000` (total ≈ `4.7e-4 ≤ 1/1500`).
* Lower side of the final log uses `log(1+t) ≥ t - (11/10)t²` (the `2t²`
  constant from the first plan would give `1.013e-3`, just over budget);
  the achieved worst case is ≈ `9.7e-4`, so the margin is thin.
* Upper side: `(1/5 - 1/16)/z² + 1/5000 ≈ 7.6e-4`.

## Extension to `z ≥ 8` (proved, 2026-12-01)

The `z ≥ 16` proofs were split into `z`-agnostic cores
(`hairI0LaplaceJ_upper_core`, `hairI0LaplaceJ_lower_core`; `middle_upper` and
`second_order_term_le` now only need `0 < z`) that take the `[1,π]` tail and the
`x⁴/x⁸` error estimates as hypotheses. The `z ≥ 16` theorems are thin wrappers; the
`*_eight` theorems supply the `z ≥ 8` constants:

* `hairI0LaplaceJ_tail_le_eight`: scaled `[1,π]` tails `≤ 1/70`
  (`e^{-11/3} ≤ 1/30`, `√(z/2π) ≤ z/7`-type bounds, `z e^{-z} ≤ 8e^{-8}`);
* `integral_Ioi_one_pow4_le_eight`: `∫₁^∞ x⁴e^{-zx²/2} ≤ e^{-2}(4/z)e^{-z/4}`;
* `hairI0LaplaceJ_lower_sharp_eight`: `J ≥ 1 + 1/(8z) - 1/50`
  (`1/90 + 1/140 + 1/3840 + 1/7000 ≈ 0.0187`);
* `log_hairBesselI0_residual_gaussian_corrected_eight`: corrected residual `≤ 1/40`;
* `log_hairBesselI0_residual_gaussian_eight`: plain residual `≤ 1/20` for `z ≥ 8`
  (was `z ≥ 11`).

The constants are much weaker than at `z = 16` because the truncation tail
`e^{-z/2}` at `z = 8` is only `e^{-4}`; below `z ≈ 8` the Gaussian-tail approach
would need a larger truncation window or the full asymptotic series.

## Extension to `z ≥ 4` (proved, 2026-12-01)

At `z = 4` the window `[-1,1]` is useless: `e^{-z/2} = e^{-2}` and the scaled tails
exceed `0.1`. `I0LaplaceGaussianFour.lean` therefore widens the window to `[-2,2]`
(the cosine bounds `cos x ≤ 1 - x²/2 + x⁴/24` and the new sextic lower bound are valid
on `[0,2]`), so truncation tails decay like `e^{-2z}` / `e^{-7z/5}`:

* lower: `J ≥ 1 + 1/(8z) - 1/300` (`1/7000 + 1/700 + 1/1920 + 1/870`);
* upper: `J ≤ 1 + 1/(8z) + 3/(5z²) + 1/90`. Since `x⁴ ≤ 4x²` on `[0,2]`, the exponent is bounded by `-(z/3)x²`, so the `x⁸` term costs `3/(5z²)` (vs `1/(5z²)`), tail on `[2,π]` via
  `cos 2 ≤ -2/5`: `∫₂^π ≤ (π-2)e^{-7z/5}`;
* `log_hairBesselI0_residual_gaussian_corrected_four`: `≤ 1/20` for `z ≥ 4`;
* `log_hairBesselI0_residual_gaussian_four_tight`: plain residual `≤ 1/11` for `z ≥ 4`
  (was `1/5`).

The proved `1/20` is still ~25× above the measured `1.9e-3` at `z = 4`; the dominant
slack is the `3/(5z²)` second-order constant (true coefficient `9/128 ≈ 0.07`) from
the `x⁴ ≤ 4x²` simplification on the wider window.

## Extension to `z ≥ 2` and the `x⁸` constant (2026-12-01)

`I0LaplaceGaussianZ2.lean` reuses the `z`-agnostic window-`[-2,2]` cores with `z ≥ 2`
numerics (`√(z/2π) ≤ 2z/7`, `z e^{-2z} ≤ 2e^{-4}`, `z e^{-7z/5} ≤ 2e^{-14/5}`, and
`∫₂^∞ x⁴e^{-zx²/2} ≤ 16e^{-2z}/(z-1)`):

* `J ≥ 1 + 1/(8z) - 1/19`, `J ≤ 1 + 1/(8z) + 3/(5z²) + 1/11`;
* corrected residual `≤ 1/4`, plain residual `≤ 1/3` for `z ≥ 2` (true plain residual at
  `z = 2` is about `0.09`).

**Why the `x⁸` constant `3/5` was not tightened.** It comes from `x⁴ ≤ 4x²` on `[0,2]`
(exponent `-(z/3)x²`). Splitting the window so the second-order term sees only
`[0,1]` (`a = 11z/24`, coefficient `≈ 0.13`) forces the mass on `[1,2]` to be bounded
crudely; estimating those bounds at `z = 4` gives `≈ 0.105` total versus the current
`3/(5·16) + 1/90 ≈ 0.049`, so the single-window bound is better where it matters. The only
cheap lever found is `1 - cos x ≥ (sin²1/2)x²` in place of `x²/3`, which moves `3/5` to
about `1/2` (≈17 %), too little to justify new pointwise machinery. A real gain
(true coefficient `≈ 0.07`) needs a different technique for the exponential factor
`e^{z x⁴/24}`, e.g. a change of variable `t = x²/2 - x⁴/24`.

### Follow-up: the `t = x²/2 - x⁴/24` substitution (numeric study, not formalized)

With `t = h(x) = x²/2 - x⁴/24` one has `∫₀² e^{-zh(x)}dx = ∫₀^{4/3} e^{-zt} F(t)/√(2t) dt`,
`F(t) = √(1 - s/12)/(1 - s/6)·(1/√(1 - s/12))…` i.e. `F = √(2t/s)/(1 - s/6)`, `s = 6 - √(36-24t)`,
`F(0)=1`, `F'(0)=1/4` (reproducing the exact `1/(8z)` term), `F(4/3) = √6 ≈ 2.449`.

* **Ceiling.** The exact quartic integral `2√(z/2π)∫₀² e^{-zh}` exceeds `1 + 1/(8z)` by
  `0.0072` at `z = 4` (`0.0018` at `z = 8`), about 5× below the current `3/(5z²)`
  (`0.0375`, `0.0094`). So the loss is in the `e^{u}` bound, not in the quartic exponent.
* **Provable polynomial forms recover only part of it.** Bounding `F(t) ≤ 1 + t/4 + βt²`
  needs `β ≈ 0.63` on all of `[0,4/3]` (`F` blows up towards `s = 6`), giving a second-order
  coefficient `3β/4 ≈ 0.47` instead of `0.6` (~22 % at `z = 4`). A two-piece bound
  (quadratic on `[0,1.1]`, constant `√6` beyond, tail via `∫ e^{-zt}/√(2t)`) gives excess
  `0.024` at `z = 4` (36 % better) and `0.004` at `z = 8` (57 % better).
* **Cost.** Formalizing needs the change-of-variables lemma
  (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` with the singular
  `t^{-1/2}` weight), Gamma moments `Γ(1/2), Γ(3/2), Γ(5/2)`, and a degree-10
  polynomial inequality `√(1-s/12) ≤ (1-s/6)(1 + h/4 + βh²)` on `s ∈ [0,4]`. The
  upper bound would improve by ~0.01 at `z = 4`, while the `[2,π]` tail (`1/90`) and
  the `u ≈ 1/(8z)` first-order term are unchanged, so the corrected residual
  (`1/20` at `z ≥ 4`) improves by well under 30 %. Not pursued.

## Follow-up 2026-12-01: kernel-branch theorem, polynomial test, third-term study

* **Kernel branch (done).** `FastKernelBranch.lean` adds `hairLogI0Fast` (asymptote
  for `z > 4`, exact `log I₀` otherwise, as in `fast_mp`) with
  `|hairLogI0Fast z - log I₀ z| ≤ 1/20` for every `z`, and
  `hairMp_fast_branch_error`: kernel error `≤ exp(1/20+1/128) - 1` whenever `1/v ≥ 4`.
  The `2e-3` budget is still a measured number; this is the rigorous bound.
* **Degree-10 polynomial inequality (feasible).** For `s ∈ [0,4]`,
  `1 - s/12 ≤ (1-s/6)² (1 + t/4 + β t²)²` with `t = s/2 - s²/24` holds for
  `β ≥ 0.63` (numeric). A standalone Lean test proved it with plain `nlinarith`
  (hints: powers of `s` and `s^k (4-s)`) for `β = 7/10` and `β = 16/25` in ~10-15 s.
  The remaining substitution cost is the change of variables and Gamma moments.
  Gain: second-order coefficient `3β/4 = 0.48` vs `0.6` (20 %), i.e. the `z ≥ 4`
  corrected bound moves from `1/20` to about `0.042`. Not pursued.
* **Rigorous `1.9e-3` at `z = 4` (not feasible with the Laplace route).** Exact
  two-term residuals: `1.14e-2` (`z=2`), `4.9e-3` (3), `1.90e-3` (4), `4.3e-4` (6),
  `1.6e-4` (8), `1.8e-5` (16); adding `25/(384 z³)` gives `8.9e-4` at `z = 4`.
  Our proved bounds are 25x (z=4) to 1000x (z=16) above these because the loss is in
  the window/inequality constants, not the number of terms, so more orders of the
  same method will not reach `2e-3`. A different route is needed: the Riccati
  equation `r' = 1 - r/z - r²` for `r = I₁/I₀` with a comparison argument
  (needs `I₀' = I₁` and the ODE for the series definition), or rigorous interval
  evaluation on a grid plus a monotonicity/Lipschitz bound. Left as future work.
