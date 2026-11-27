# Fast hair BSDF benchmark (2026-11-27)

Measured by `tests/hair_fast_compare.py` over **225 cases** (5 fixed reference
cases + 20 deterministic randomized cases added to `HairSpec/Reference.lean`,
plus 200 seeded random cases). Exact reference: `hair_full_reference.py`.

| metric | value |
|---|---|
| worst absolute response error | `1.535626e-03` |
| median absolute error | `1.195918e-06` |
| p95 absolute error | `4.182576e-04` |
| declared `energy_budget` | `2.000000e-03` |
| exact timing (225 cases) | `0.0612 s` |
| fast timing (225 cases) | `0.0045 s` |
| measured speedup | `13.47x` |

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

## Next optimization

Tabulate the longitudinal `M_p` density directly and accept precomputed frame
angles from the host, then re-run this benchmark. Re-measure the error budget
after each table is introduced; fitted tables remain labeled non-rigorous.

## Precomputed fiber frame

`tests/hair_fast_compare.py` also benchmarks a variant where the host supplies
`sin/cos` of the fiber frame (as the design intends). On the same 225 cases:

| evaluation | exact | fast | speedup |
|---|---|---|---|
| angles computed inside the kernel | 0.0611 s | 0.0046 s | 13.41x |
| precomputed frame | 0.0611 s | 0.0042 s | **14.42x** |

Error is unchanged because the same angles are used on both sides. The gain is
modest because `I₀`/`sinh` were already removed; it confirms that frame
reconstruction is no longer the dominant cost.

## Negative result: direct 3D `M_p` LUT (do not adopt as-is)

## Negative result: replacing Fresnel

Two replacements for the exact Fresnel factor were measured on the same 225
cases:

- Schlick approximation `F₀ + (1−F₀)(1−μ)⁵`: worst response error
  `8.725e-2`, far above the `2e-3` budget — rejected.
- 32×129 bilinear LUT over `(η, μ)`: worst response error `1.462e-3`
  (within budget), but the lookup is **slower** than the exact Fresnel helper
  (`0.00451 s` vs `0.00433 s`, `0.96x`) — rejected for lack of benefit.

The exact Fresnel helper remains in the fast kernel. `fast_fresnel` and the
`schlick` flag in `tests/hair_fast_compare.py` are experiment-only helpers,
not part of the shipped fast path.

## Negative result: direct 3D `M_p` LUT (do not adopt as-is)
and benchmarked on the same 225 cases. Interpolating `log M_p` trilinearly gave
worst error `3.031e-3` and speedup `9.17x` — worse than the asymptotic path on
both counts (the interpolation error outweighs the saved `log I₀` work). The
generated table and generator were removed; the asymptotic kernel remains the
fast profile. A future LUT needs finer `q` sampling or a structure-aware
(e.g. `log I₀`-only) parameterization before it can win.
