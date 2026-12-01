# Fast hair BSDF benchmark (2026-11-27)

Measured by `tests/hair_fast_compare.py` over **275 cases** (5 fixed reference
cases + 70 deterministic randomized cases added to `HairSpec/Reference.lean`,
plus 200 seeded random cases). Exact reference: `hair_full_reference.py`.

| metric | value |
|---|---|
| worst absolute response error | `5.720039e-04` |
| median absolute error | `9.330335e-08` |
| p95 absolute error | `5.634028e-05` |
| declared `energy_budget` | `2.000000e-03` |
| exact timing (275 cases) | `0.0883 s` |
| fast timing (275 cases) | `0.0059 s` |
| measured speedup | `15.02x` |

The `exp(-x)` LUT was refined from 128 to 512 cells: its empirical worst error
dropped from `4.733e-4` to `3.026e-5`, and the full-response worst error from
`1.536e-3` to `5.720e-4`. The table remains fitted non-rigorous data.

Expanding the grid exposed a boundary bug: `fast_exp_neg` clamped arguments
beyond `±8`, which is wrong for large *negative* arguments of the trimmed
logistic. Out-of-range negative arguments now fall back to `math.exp(-x)`;
worst error returned to `1.536e-3`.

The exact I₀ series was extended from 40 to 400 terms in both the Python
reference and `HairSpec/Reference.lean`: 40 terms truncate badly for the large
arguments (`z ≈ 20…170`) produced by small longitudinal variance, so the
earlier 40-term "exact" values were not trustworthy. The fast evaluator now
uses the log-asymptotics `log I₀(z) ≈ z − ½log(2πz) + 1/(8z) + 1/(16z²)` and
`log sinh(y) ≈ y − log 2` for large arguments, with the exact helpers retained
only for small arguments.

## Interpretation

The response error is inside the declared budget and the prototype now shows a
real speedup: the hot path replaces `exp(-x)` with the fitted piecewise-linear
LUT and replaces the `I₀` series and `sinh` with log-asymptotics for large
arguments. `sin`/`cos` are still called for frame reconstruction; accepting
precomputed frame angles from the host would remove those.

The asymptotic formula is fitted/approximate data, not a proved bound; the
error numbers above are empirical.

## Rigorous LUT error bounds

`verif/lean/HairSpec/FastRigor.lean` proves, without axioms:

- `exp_neg_lipschitz`: `exp(-x)` is 1-Lipschitz on `[0, ∞)`.
- `linearInterp_error_le_half`: any 1-Lipschitz function's uniform-grid chord
  error is at most `h/2`.
- `exp_lut_cell_error` and `exp_lut_512_cell_error`: the `h = 1/64` LUT cell
  error is at most `1/128`.
- `expLut512_error_le`: for the actual clamped cell lookup (`k = min ⌊64x⌋ 511`)
  the pointwise error on the whole domain `[0, 8]` is at most `1/128`.
- `linearInterp_error_le_of_node_error` and `exp_lut_512_cell_error_of_nodes`:
  if the stored node values are within `δ` of `exp(-a_k)`, the interpolated
  value is within `δ + 1/128`. This separates the fitted-table rounding error
  from the interpolation error.
- `hairLogistic_exp_lipschitz` and `hairLogistic_expLut512_error`: the trimmed
  logistic is 1-Lipschitz in the exponential variable, so the proved `1/128`
  exponential error propagates with a `1/s` factor:
  `|logistic_lut − logistic| ≤ (1/128)/s`.
- `log_sinh_asymptotic_error`: for `y ≥ 4` the large-argument approximation
  `log sinh y ≈ y − log 2` has error at most `1/128`.
- `FastLogError.exp_hairMp_log` / `hairMp_log_error`: the exact log identity and
  the composition rule `|direct − exact| ≤ exact·(exp(ε₁+ε₂) − 1)` for log
  errors `ε₁` in `I₀` and `ε₂` in `sinh`. `hairMp_log_error_sinh` substitutes
  the proved `sinh` bound, leaving the `log I₀` asymptotic as the sole analytic
  input for the longitudinal lobe.

### Conditional longitudinal-kernel certificate

`HairSpec/FastLogError.lean` proves that log errors `ε₁` (in `I₀`) and `ε₂`
(in `sinh`) give relative longitudinal-kernel error at most
`exp(ε₁+ε₂) − 1`. The `sinh` term is proved `≤ 1/128`
(`log_sinh_asymptotic_error`). The remaining `I₀` input is measured by
`tests/hair_fast_compare.py`. **Update 2026-12-01:** the `I₀` input is now proved.
The kernel uses the three-term asymptote
`z − log(2πz)/2 + 1/(8z) + 1/(16z²) + 25/(384z³)` for `z > 4`;
`HairSpec.logI0_asymptotic_three_term_bound` proves
`|A₃ − log I₀| ≤ 5/(16z⁴) ≤ 5/4096` for all `z ≥ 4` (Riccati comparison, see
`hair-riccati-plan-2026-12-01.md`), and `HairSpec.hairMp_fast_branch3_error_one_percent`
gives a relative kernel error `≤ exp(5/4096 + 1/128) − 1 < 1 %` with no measured
input. With the sharp sinh bound (`HairSpec.log_sinh_asymptotic_error_sharp`, `1/2900`
instead of `1/128`; true error `3.355e-4` at `y = 4`) this tightens to
`exp(5/4096 + 1/2900) − 1 = 1.567e-3` (`hairMp_fast_branch3_error_sharp_div_600`, `≤ 1/600`). The sampled check now reports worst `8.850e-04` (at `z = 4`) against the proved
budget `5/4096 = 1.2207e-03`.
(Historical, two-term asymptote: measured worst `1.902259e-03`, conditional bound
`exp(1.902259e-03 + 1/128) − 1 ≈ 9.76e-3`; the composition inequality itself is
`hairMp_log_error_sinh`.)

The stored table's `δ` is measured empirically by`scripts/gen-hair-fast-table.py`: the 513 node entries round-trip to the same
doubles as `math.exp(-k/64)`, and the largest half-ulp is `1.11e-16`, so
`δ ≤ 1e-15` is a safe measured value (not a Lean proof, since it relies on the
host `exp`). Even with `δ = 1e-9`, the interpolation term `1/128` dominates the
LUT error.

These bound the *interpolation*, *node-perturbation*, *logistic*, *log-domain*
and *response-assembly* errors (`ResponseRigor.lean`; see
`doc/validation/hair-response-error-2026-11-28.md`). The `log I₀` asymptotic
now also has a rigorous (loose `≤ 10`) Lean bound (`LogI0Asymptotic.lean`);
the measured `1.9e-3` remains the practical value.

## Next optimization

Tabulate the longitudinal `M_p` density directly and accept precomputed frame
angles from the host, then re-run this benchmark. Re-measure the error budget
after each table is introduced; fitted tables remain labeled non-rigorous.

## Precomputed fiber frame

`tests/hair_fast_compare.py` also benchmarks a variant where the host supplies
`sin/cos` of the fiber frame (as the design intends). On the 275-case grid:

| evaluation | exact | fast | speedup |
|---|---|---|---|
| angles computed inside the kernel | 0.0611 s | 0.0046 s | 13.41x |
| precomputed frame | 0.0611 s | 0.0042 s | **14.42x** |

Error is unchanged because the same angles are used on both sides. The gain is
modest because `I₀`/`sinh` were already removed; it confirms that frame
reconstruction is no longer the dominant cost.

## Full-suite status

Two attempts at `ctest --test-dir build -j8 -LE slow` were cancelled by
server restarts. A third attempt reached 67/180 tests before being terminated
by the 600s harness timeout. Its log also shows an unrelated build failure in
another agent's in-progress `MtlxSpec` work:

```
ld.lld: error: undefined symbol: initialize_MtlxSpec_Extension_RoundHalfAway
clang: error: linker command failed with exit code 1
```

That failure is outside the hair library. `scripts/check-hair-all.sh` runs all
hair-specific gates and passes; the full suite needs the other agent's
`MtlxSpec` work to converge first.

## Negative result: higher-order I₀ asymptotics

Adding the 1/z³ and 1/z⁴ terms to `log I₀` reduced the sub-formula relative
error at `z = 5` from `8.39e-4` to `1.56e-4`, but the full-response worst error
stayed at `1.536e-3` and the speedup dropped from `13.52x` to `11.64x`. The
extra divisions are not worth it; the two-term correction
`1/(8z) + 1/(16z²)` remains the shipped fast kernel.

## Negative result: replacing Fresnel

Two replacements for the exact Fresnel factor were measured on the 225-case
grid:

- Schlick approximation `F₀ + (1−F₀)(1−μ)⁵`: worst response error
  `8.725e-2`, far above the `2e-3` budget — rejected.
- 32×129 bilinear LUT over `(η, μ)`: worst response error `1.462e-3`
  (within budget), but the lookup is **slower** than the exact Fresnel helper
  (`0.00451 s` vs `0.00433 s`, `0.96x`) — rejected for lack of benefit.

The exact Fresnel helper remains in the fast kernel. `fast_fresnel` and the
`schlick` flag in `tests/hair_fast_compare.py` are experiment-only helpers,
not part of the shipped fast path.

## Negative result: direct 3D `M_p` LUT (do not adopt as-is)

A 32×33×33 log-domain LUT over `(v, sinθᵢ·sinθₒ, cosθᵢ·cosθₒ)` was generated
and benchmarked on the same grid. Interpolating `log M_p` trilinearly gave
worst error `3.031e-3` and speedup `9.17x` — worse than the asymptotic path on
both counts. The generated table and generator were removed; the asymptotic
kernel remains the fast profile. A future LUT needs finer `q` sampling or a
structure-aware parameterization before it can win.
