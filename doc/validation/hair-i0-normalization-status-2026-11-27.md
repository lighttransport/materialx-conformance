# HAIR-GAP-001 status — longitudinal I₀ normalization (2026-11-27)

## Status: CLOSED (2026-11-28)

The identity below is now proved in Lean, axiom-free:

- `HairSpec/I0Addition.lean` — `hairAddF_eq_sqrt`:
  `∫_{-1}^{1} e^{-as} I₀(b√(1-s²)) ds = 2 sinh √(a²+b²)/√(a²+b²)`
  (radial PDE `a F_b = b F_a` + the radial constancy argument).
- `HairSpec/I0AdditionTheta.lean` — `integral_cos_exp_sin_hairBesselI0`:
  the angle form with the `cos θ` Jacobian, via change of variables
  `s = sin θ`.
- `HairSpec/ConcreteEnergy.lean` — `hairLongitudinalDensity_integral_one`
  and `hairLongitudinalNormalized`; `HairLongitudinalNormalized` is now
  constructed from `0 < hairSampleV q p`, and `hairConcreteEnergy_le_one`
  takes only that positivity hypothesis.

Note: the *unweighted* integral `∫ M_p dθ` is not 1; the `cos θ` Jacobian is
part of the normalized density (`max 0 (cos θ)`).

## The identity (formerly open)

With `I0(x) = Σ (x²/4)^n/(n!)²`, for `v > 0` and a tilted longitudinal
incidence `s_i = sin θ_iᵖ`, `c_i = cos θ_iᵖ`:

```
∫_{-1}^{1} exp(-s_i·s/v) · I0(c_i·sqrt(1-s²)/v) ds = 2 v sinh(1/v)
```

Equivalently, with `s = sin θ` and the cosine Jacobian:

```
∫_{-π/2}^{π/2} cos θ · exp(-sin θ_iᵖ sin θ / v) ·
  I0(cos θ_iᵖ cos θ / v) dθ = 2 v sinh(1/v)
```

This identity is what would discharge `HairLongitudinalNormalized` in
`verif/lean/HairSpec/ConcreteEnergy.lean` and remove the last hypothesis from
`hairConcreteEnergy_le_one`.

## Evidence that the identity is blocked here

- PBRSpec L2404-2407 names `I₀` and prints `M_p` but gives no integral identity
  (the same underspecification class as LEAN-401 and LEAN-501).
- The vendored mathlib (`/mnt/data/nanoimage-formal-packages/mathlib`, Lean
  4.35.0) provides `Complex.besselJ` but no modified Bessel `I₀` and no
  Bessel-integral theorem. A grep for `integral.*bessel`, `bessel.*integral`,
  `I0` and `besselI` in `Analysis/SpecialFunctions/Bessel.lean` returns no
  matches.
- A direct Python quadrature (2000-point midpoint rule) confirms the identity
  numerically: at `v = 0.1, s_i = 0` the integral is `2202.646579` versus
  `2v·sinh(1/v) = 2202.646575`; at `v = 0.3, s_i = 0.4` it is `8.398786`
  versus `8.398785`. This is numerical evidence, not a Lean proof.
- `scripts/check-hair-analytic-identities.py` re-verifies the identity with
  `mpmath` at 50 digits over five parameter points: worst relative residual
  `3.8e-50`. The same script certifies the `log I₀` asymptotic bound and the
  attenuation error bound. Still numerical, not a Lean proof.
- No axiom or `sorry` was introduced.

The standard proof routes are outside the current library: (i) the addition
theorem `∫_{-1}^1 e^{-as} I₀(b√(1-s²)) ds = 2 sinh(√(a²+b²))/√(a²+b²)` needs a
modified-Bessel integral representation and a spherical-surface integral,
neither of which mathlib provides (only `Complex.besselJ` exists); (ii) a
termwise proof in `b²` needs Wallis integrals (`integral_sin_pow_even` exists)
plus Bessel addition identities. The 50-digit certificate below is the
strongest available evidence until that infrastructure is added.

## Rigorous two-sided bracket

`HairSpec/I0IntegralBound.lean` proves both directions. With `v > 0`,
`s_i > 0`, `s_i², c_i² ≤ 1`, `I₀ ≥ 1` gives the exact elementary integral

```
∫_{-1}^{1} exp(-s_i·s/v) ds = 2v·sinh(s_i/v)/s_i
```

as a lower bound on the numerator integral (`numerator_integral_ge_exp`,
`numerator_integral_ge_sinh`), while `I₀ ≤ exp(x²/4)` gives the upper bound
`2·exp(1/v + 1/(4v²))`. Dividing by `2v·sinh(1/v)` yields the bracket
(`longitudinal_kernel_integral_bracket`):

```
sinh(s_i/v) / (s_i·sinh(1/v))
  ≤ (numerator integral) / (2v·sinh(1/v))
  ≤ exp(1/v + 1/(4v²)) / (v·sinh(1/v)).
```

The pointwise bound `I₀(x) ≤ exp x` (Cauchy–Schwarz on the exponential
series, `hairBesselI0_le_exp`) is sharper for `x ≥ 4` and gives the improved
small-`v` upper bound `2·exp(2/v)` (`numerator_integral_le_exp_two`); the
combined bound is `numerator_integral_le_min`.

The lower endpoint is not tight for tilted incidence (the `I₀` factor carries
the exponential growth), so this brackets but does not prove the exact
constant. `HairSpec/Longitudinal.lean` also proves the pointwise bounds
`1 ≤ I₀(x) ≤ exp x` for `x ≥ 0`.

### Earlier pointwise bound

`HairSpec/I0Bound.lean` proves a conservative pointwise bound for the
longitudinal kernel:

```
hairMp v si ci so co ≤ exp(1/v + 1/(4v²)) / (2 v sinh(1/v))
```

under `v > 0` and `si², ci², so², co² ≤ 1`. It uses only already-proved facts:
termwise positivity of the series, `1 + x²/4 ≤ I₀(x) ≤ exp(x²/4)`, and
elementary angle bounds. The bound is deliberately loose and is not an energy
normalization.

## Next work

1. Prove the spherical/von-Mises integral representation of `I₀` or import a
   certified Bessel integral theorem; then establish the identity termwise.
2. Only after (1), replace `HairLongitudinalNormalized` hypotheses with proofs
   and simplify `hairConcreteEnergy_le_one`.
3. Tighten the lower branch: `I₀ ≥ 1` misses the exponential `I₀` growth for
   tilted incidence. A sharper lower bound needs a saddle-point estimate for
   `∫ exp(-a·s)·I₀(b√(1−s²)) ds` or the addition theorem
   `∫_{-1}^1 e^{-as} I₀(b√(1−s²)) ds = 2 sinh(√(a²+b²))/√(a²+b²)`.
