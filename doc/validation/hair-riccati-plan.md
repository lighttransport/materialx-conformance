# Plan: rigorous log-I0 residual at z >= 4 via the Riccati equation

Status: **COMPLETE (M1-M6)** (`I0Riccati.lean`, `I0RiccatiBarrier.lean`; option (b), three-term asymptote chosen by the user). Written 2026-12-01 at `b7f71cf`.
Goal: replace the `1/20` (z >= 4) residual bound by a bound within ~15 % of the true
two-term residual `1.9e-3` (z = 4), so the measured `I0_LOG_BUDGET = 2e-3` in
`tests/hair_fast_compare.py` becomes (almost) a theorem, and the rigorous fast-kernel
error drops from `exp(1/20+1/128)-1 ≈ 5.9 %` to about `exp(1/128+0.002)-1 ≈ 1.0 %`.

## Why not the Laplace method

The proved bounds are 25x (z=4) to 1000x (z=16) above the true residual; the loss is in
window/inequality constants, so more orders do not help (see the residual doc).

## The argument

Let `L = log I0`, `r = L' = I1/I0`, `A(z) = z - log(2πz)/2 + 1/(8z) + 1/(16z²)`,
`a = A'`, `R = A - L`, `ρ = R' = a - r`.

1. `I0' = I1`, `I1' = I0 - I1/z` give the Riccati equation `r' = 1 - r/z - r²`.
2. `δ(z) := a' - (1 - a/z - a²)` is an **exact rational function** (checked with sympy):
   `δ = 25/(64z⁴) + 1/(32z⁵) + 1/(64z⁶) > 0`.
3. Subtracting, `ρ' = δ - (1/z + a + r)ρ = δ - (1/z + 2a)ρ + ρ²`
   (a scalar ODE in `ρ` with explicit coefficients, using `r = a - ρ`).
4. Comparison on `[4, ∞)`, given `0 ≤ ρ(4) ≤ K(4)` with `K = c/z⁴`:
   * lower barrier `0`: at `ρ = 0`, `ρ' = δ > 0`, so `ρ ≥ 0`;
   * upper barrier `K`: need `δ < (1/z + 2a)K - K² + K'`, i.e. roughly
     `c(1/z + 2a - 4/z) > z⁴δ`; at z=4 this gives `c ≈ 0.42` (hand estimate).
5. Hence `R' = ρ ∈ [0, c/z⁴]`: `R` is increasing with `R' ≤ c/z⁴`.
6. If `R(z) → 0` as `z → ∞`, then `-c/(3z³) ≤ R(z) ≤ 0` for `z ≥ 4`.
   Hand estimate at z = 4: `0.42/192 ≈ 2.2e-3` (true `1.9e-3`).

(Alternative to step 4: integrating factor `μ = z e^{A} I0`, `μ' = μ(1/z + a + r)`,
`(μρ)' = μδ`; the barrier route is simpler because it needs no integrals.)

## Milestones (new files, additive; each ends with build + audit + commit)

| # | File | Content | Size / risk |
|---|---|---|---|
| M1 | `I0Riccati.lean` | `I1 ≥ 0` (from `hairBesselI0_mono_abs`), `HasDerivAt` of `r = I1/I0`, Riccati identity, `HasDerivAt` for `R` and `ρ`, ODE for `ρ`. Uses `hasDerivAt_hairBesselI0`, `hasDerivAt_hairBesselI1`, `hairBesselI0_ode` (all exist in `I0BesselODE.lean`). | ~150 lines, low |
| M2 | `I0RiccatiBarrier.lean` | exact `δ`, `δ > 0`, and the barrier inequality `δ < (1/z+2a)K - K² + K'` on `z ≥ 4` as polynomial inequalities (`field_simp` + `nlinarith`; same technique as the z²-polynomial test). | ~100 lines, low-med |
| M3 | `I0SeriesI1.lean` | initial data `0 ≤ ρ(4) ≤ K(4)`, i.e. `a(4) - K(4) ≤ I1(4)/I0(4) ≤ a(4)`. Needs `I1 = Σ (z/2)^{2n+1}/(n!(n+1)!)` (termwise derivative of the `besselI0Term` series via `hasDerivAt_tsum`, or the integral definition) and rational partial sums with tail bounds at z = 4. Needed accuracy ~3e-4. | ~250 lines, **highest risk** |
| M4 | `I0RiccatiBound.lean` | scalar comparison (Mathlib `image_le_of_deriv_right_lt_deriv_boundary`-type lemmas, strict barrier) giving `0 ≤ ρ ≤ K` on `[4,∞)`. | ~150 lines, med |
| M5 | `I0RiccatiLimit.lean` | `R(z) → 0`. Reuse `hairI0LaplaceJ_lower_core` with `a = 1/(480z)`, `b = 7/(96z³)`, `e1, e4` from the existing exponential tail bounds, and `hairI0LaplaceJ_upper_core`; then `log J → 0`. Then monotone `R` plus `R → 0` gives the two-sided bound. | ~150 lines, med |
| M6 | `LogI0RiccatiFast.lean` | `logI0_asymptotic_corrected_riccati` (`z ≥ 4`), new `hairLogI0Fast_error'` and `hairMp_fast_branch_error'` with `exp(ε + 1/128) - 1`; docs, README, audit count, `resume-hair.md`. | ~80 lines, low |

Total ≈ 800 lines. M1/M2/M4 are routine; M3 and M5 carry the risk.

## Risks and fallbacks

* **M3 (I1 series).** If the termwise-derivative proof stalls, fall back to getting
  `r(4)` from convexity of `I0` plus `I0` partial sums at nearby points (cruder, may
  need a looser `c`), or move the anchor to a point with easier numerics.
* **M5 (limit).** If the Laplace-core instantiation is awkward, anchor instead at
  `z = 16` using the existing `|R(16)| ≤ 1/1000`: this gives `|R| ≤ 1/1000 + ∫_z^16 K`,
  about `3e-3` at z = 4 (weaker, but still ~7x better than `1/20`).
* **Barrier tightness.** The two-term residual at z = 4 is `1.902e-3` against the
  current budget `2e-3` (5 % slack), so the rigorous two-term bound will land near
  `2.2e-3`, not below `2e-3`.

## Decision for the user (blocks M6 wording only)

* **(a) Keep the two-term kernel.** Prove `|R| ≤ 2.5e-3`, and raise the measured
  `I0_LOG_BUDGET` to `2.5e-3`.
* **(b) Add the third term `25/(384 z³)` to the kernel** (one extra multiply-add in
  `fast_log_i0` and in `hairLogI0Fast`). Measured residual at z = 4 falls to
  `8.85e-4`, `δ = O(z⁻⁵)` (exact: `25/(512z⁷) + 33/(512z⁶) + 13/(16z⁵)`), barrier
  `K = c/z⁵` with `c ≈ 1.1`, bound `c/(4z⁴) ≈ 1.1e-3`, so the existing `2e-3` budget
  becomes a theorem with 2x slack. Recommended.

Constants other than the exact `δ` formulas are hand estimates and must be recomputed
in M2.

## Progress log

* M1 (`I0Riccati.lean`) and M2 (`I0RiccatiBarrier.lean`) proved with option (b).
  Exact defect for the three-term asymptote:
  `δ = 13/(16z⁵) + 33/(512z⁶) + 25/(512z⁷) + 625/(16384z⁸)`.
  Barrier `K = 5/(4z⁵)` (`c = 5/4`; `c = 6/5` also works numerically, `c = 11/10` does not);
  margin in the polynomial at `z = 4` is `≈ 0.078`. The eventual bound is
  `|R| ≤ c/(4z⁴) = 5/(16z⁴) ≈ 1.2e-3` at `z = 4`.
* Audit count rose 1189 → 1246 theorems because the new modules import
  `I0BesselODE`, which brings it (and its imports) under the audit; all pass.
* M3 (`I0SeriesI1.lean`, `I0RiccatiInit.lean`) proved: `I₁` series by termwise
  differentiation (`hasDerivAt_tsum_of_isPreconnected`), enclosures
  `I₀(4) ∈ [11.301, 11.302]`, `I₁(4) ∈ [9.759, 9.760]`, hence
  `0 ≤ ρ(4) ≤ K(4)` (`hairRicRho_four_bounds`). Margin: true `r(4) = 0.863523` against
  the window `[0.863251, 0.864471]`, so the tight side was `2.7e-4`; 8 series terms
  plus a `1/20` geometric tail were enough. Audit now 1290 theorems / 59 modules.
* M4 (`I0RiccatiBound.lean`) proved: `0 ≤ ρ(z) ≤ 5/(4z⁵)` for `z ≥ 4`
  (`hairRicRho_bounds`), so `R = A - log I₀` is monotone on `[4,∞)` and
  `R(Z) - R(z) ≤ 5/(16z⁴) - 5/(16Z⁴)` (`hairRicResid_increment_le`). Audit 1304 / 60.
  With `R(Z) → 0` (M5) this yields `-5/(16z⁴) ≤ R(z) ≤ 0`.
* M5 (`I0RiccatiLimit.lean`) proved: `J → 1` via an explicit bound
  `|J-1| ≤ hairJDevBound` (upper core with `ε = (2/sin 1)·z e^{-(1-cos 1)z} + π z e^{-z}`;
  lower core with `e1 = 4e^{-z/2}`, `e4 = (59/180) z e^{-z/4}`, `a = 1/(480z)`,
  `b = 7/(96z³)`), then `log J → 0` and `R → 0`. Result:
  `logI0_asymptotic_three_term_bound : |A₃(z) - log I₀(z)| ≤ 5/(16z⁴)` for `z ≥ 4`
  (`1.22e-3` at `z = 4`, versus measured `8.85e-4`). Audit 1331 / 61.
* M6 done: `LogI0RiccatiFast.lean` (`hairLogI0Fast3`, error `≤ 5/4096`,
  `hairMp_fast_branch3_error`, `≤ 1 %` corollary). Kernel edit: `fast_log_i0` in
  `tests/hair_fast_compare.py` and `scripts/check-hair-analytic-identities.py` gained
  `+ 25/(384 z³)`; `I0_LOG_BUDGET` set to the proved `5/4096`. Measured worst
  `8.850e-04` at z = 4; kernel response worst `5.72e-4` unchanged.

* Follow-up (2026-12): `I0RiccatiSharp4.lean` uses the monotone residual to get a
  uniform `|A₃ − log I₀| ≤ 886·10⁻⁶` on `z ≥ 4` from a 16-term `I₀(4)` enclosure;
  `I0_LOG_BUDGET` is now `886e-6` and the kernel bound `exp(886e-6 + 1/2900) − 1 < 1/800`.
  The superseded Laplace/log-I₀ chain was pruned to the 35 declarations the
  Riccati limit needs (`I0Laplace.lean`).
