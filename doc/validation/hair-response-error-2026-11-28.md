# Four-lobe response error propagation (2026-11-28)

`verif/lean/HairSpec/ResponseRigor.lean` closes the response-assembly part of
the hair formalization: perturbations of the crossing transmittance `T`, the
longitudinal factors `M_p` and the azimuthal factors `N_p` are propagated
through the four attenuation factors and the four-lobe response sum. No
axioms, no `sorry`.

## Attenuation factors

With the exact Fresnel factor `F ∈ [0,1]`, transmittance `T, T' ∈ [0,1]`,
`|T' - T| ≤ ε`, and a denominator lower bound `c ≤ 1 - F·T`, `1 - F·T'`
(`c > 0`), `hairAttenuation_error` proves uniformly over the four lobes

```
|A_p(F, T') - A_p(F, T)| ≤ ε · (3 + 3/c²).
```

The `TRRT` case is the geometric-series factor
`(1-F)²F²T³/(1-FT)`; its difference factors as
`(1-F)²F² (T'-T) B / ((1-FT')(1-FT))` with `|B| ≤ 3`, which gives the
`3/c²` constant. The `R` lobe is constant, `TT` contributes `ε`, `TRT`
contributes `2ε`.

## Response sum

`hairResponse` is the four-lobe sum
`∑_{p∈{R,TT,TRT,TRRT}} A_p(F,T) · M_p · N_p`, indexed by `Fin 4` through
`hairLobeOf`. `abs_mul_three_error` bounds one perturbed product:

```
|a'm'n' - amn| ≤ αMN + AβN + AMγ
```

for `|a'-a| ≤ α`, `|m'-m| ≤ β`, `|n'-n| ≤ γ` and factor bounds. Summing the
four terms gives `hairResponse_error`:

```
|response(F,T',M',N') - response(F,T,M,N)|
  ≤ 4 · (α·Mmax·Nmax + β·Nmax + Mmax·γ),
α = ε·(3 + 3/c²).
```

`hairClosure_response_eq` shows that the actual closure response
`(hairClosure q).response q i` is exactly this sum with
`T = hairSampleT q i`, `M p = tint p i · hairSampleM q p`,
`N p = hairSampleN q p` and exact `F = hairSampleF q`.

## Coupling to the fast kernel

The inputs feed the response bound as follows:

| quantity | error bound | source |
|---|---|---|
| `T` (LUT) | `ε = δ + 1/128` | `FastRigor.expLut512_error_le`, node `δ` |
| `M_p` (log-domain) | `β = M_p·(exp(ε₁+1/128) - 1)` | `FastLogError.hairMp_log_error_sinh` |
| `N_p` (logistic) | `γ = (1/128)/s` | `FastRigor.hairLogistic_expLut512_error` |
| `F` (Fresnel) | `0` (computed exactly) | — |

The `I₀` log error `ε₁` is the only measured input (worst `1.902259e-3` on
`z ∈ [4,400]` from `tests/hair_fast_compare.py`); the assembly itself is
proved.
