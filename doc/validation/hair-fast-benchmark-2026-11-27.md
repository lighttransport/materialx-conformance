# Fast hair BSDF benchmark (2026-11-27)

Measured by `tests/hair_fast_compare.py` over **225 cases** (5 fixed reference
cases + 20 deterministic randomized cases added to `HairSpec/Reference.lean`,
plus 200 seeded random cases). Exact reference: `hair_full_reference.py`.

| metric | value |
|---|---|
| worst absolute response error | `5.719288e-04` |
| median absolute error | `3.292305e-07` |
| p95 absolute error | `9.341123e-05` |
| declared `energy_budget` | `2.000000e-03` |
| exact timing (225 cases) | `0.0085 s` |
| fast timing (225 cases) | `0.0087 s` |
| measured speedup | `0.98x` |

## Interpretation

The response error is comfortably inside the declared budget, but the current
prototype replaces only `exp(-x)` with the fitted piecewise-linear LUT in
`materialx/hair/1.0/hair_fast_table.json`. It still calls `sin`, `cos`, `I₀`
and `sinh` through the exact helpers, so **there is no measured speedup yet**.
The table check is a drift gate, not a performance result.

## Next optimization

Remove the remaining transcendentals from the hot path per
`doc/validation/hair-fast-bsdf-design-2026-11-27.md`: tabulate the longitudinal
`M_p` density and the trimmed logistic CDF ratio, accept precomputed frame
angles, then re-run this benchmark. The error budget should be re-measured
after each table is introduced; fitted tables remain labeled non-rigorous.
