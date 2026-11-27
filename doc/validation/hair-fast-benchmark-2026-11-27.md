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
