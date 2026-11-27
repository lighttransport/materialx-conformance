# HAIR-GAP-001 status — longitudinal I₀ normalization (2026-11-27)

## Exact statement still open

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
- No axiom or `sorry` was introduced.

## Rigorous fallback proved (updated)

`HairSpec/I0IntegralBound.lean` additionally proves measurability of the
`I₀` series and a rigorous upper bound on the numerator integral

```
∫_{-1}^{1} exp(-s_i·s/v) I₀(c_i√(1−s²)/v) ds
  ≤ 2 exp(1/v + 1/(4v²))
```

and on the normalized longitudinal integral
`exp(1/v + 1/(4v²))/(v sinh(1/v))`. `HairSpec/Longitudinal.lean` proves the
pointwise lower bound `1 ≤ I₀(x)`. These bracket the kernel but do not prove
the exact constant.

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
3. In parallel, tighten the fallback to a usable upper bound on the
   `∫_{-1}^1` integral (the current pointwise bound becomes very loose for
   small `v`).
