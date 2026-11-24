# Analytic slope-plane route for the grazing sliver mass (2026-11-24)

The Lean identities in `MtlxSpec/Extension/SlopeIncidence.lean` give, for
`h = slopeHalf q`, `A(q) = view_z + view_x q₁ + view_y q₂` and `r² = 1+q₁²+q₂²`:

```
c(q) = view·h = A / sqrt(r²)
(reflected view h)_z = (2A - view_z r²) / r²
```

The unnormalised visible-normal density in slope coordinates is
`P22(|q|) · max(0, A)` (the integrand of `EnergyDisc.lintegral_slope_plane`, whose
integral is `(view_z + sqrt(alpha² + (1-alpha²) view_z²))/2`).

## Sublevel bound

On the visible set `A > 0`, the indicator of `c < rho` satisfies

```
1{c < rho} = 1{A < rho sqrt(r²)} <= (rho sqrt(r²) / A)^(3/2).
```

Hence the unnormalised sliver mass is at most

```
rho^(3/2) * ∫ P22(|q|) max(0,A) * (sqrt(r²)/A)^(3/2) dq
         = rho^(3/2) * ∫ P22(|q|) r^3 / sqrt(A) dq,
```

(where `r² = 1+q₁²+q₂²`).  Note `A / sqrt(c) = sqrt(A·r²)` is the integrand for
`c^(-1/2)`; the `c^(-3/2)` moment needs `r³/sqrt(A)`, so the slope identity alone does
NOT reduce it to `lintegral_slope_plane`.  This correction invalidates the earlier
Cauchy–Schwarz sketch.

which is finite: near `A = 0` the singularity is `A^(-1/2)` (integrable in q₁), and for
large `|q|` the Student-t tail `P22 ~ 1/|q|⁴` beats `r^(3/2)`. (Using exponent 2 would
give `A^(-1)`, which diverges logarithmically; this is why p = 3/2 is the right choice.)

The normalisation factor is `2 G1 / view_z`, with
`G1 = 2 view_z / (view_z + sqrt(alpha² + (1-alpha²) view_z²))`.

## Measured constants at the herr cell

alpha = 0.15, view_z = 1/16 (entering eta = 2/3):

```
E[c^(-3/2)] under capInputMeasure ~= 24.66   (800x800 UV quadrature)
Markov mass bound at rho = 1e-4: 2.47e-5 < 3/10000 budget
```

The existing `SliverMoment.measure_sublevel_le_inverse_sq` proves the p = 2 version of
this Markov step generically; the p = 3/2 version differs only by replacing `rho²·c⁻²`
with `rho^(3/2)·c^(-3/2)` and using the finite p = 3/2 moment.

## Status

The slope identities and the generic Markov lemma are proved in Lean. The remaining
formal obligations are the finite `p = 3/2` moment bound under the visible measure and
the transport from `capInputMeasure` to the slope-plane density. No herr replacement or
final certified theorem is claimed.

**Correction (2026-11-25).** The earlier suggestion that `incidence_inv_sqrt`
(`A/sqrt(A/r) = sqrt(A*r)`) reduces the p = 3/2 moment to `lintegral_slope_plane` was
incorrect: that identity concerns `A·c^(-1/2)`, whereas the p = 3/2 moment integrand is
`r³/sqrt(A)`. The moment is finite in measured quadrature but still needs a new Lean
integrability estimate; no such proof is claimed.
