# Joint-weight envelope and piecewise certified evaluator — P1 derivation (2026-11-23)

Status: **P1 derivation complete, numerical checks pass**. No Lean theorem, no shipped
constant, no renderer change. This note records the mathematical step that replaces the
factorwise binary32 error chain of `binary32-lobe-error-2026-11-20.md` with a *joint*
envelope on the composed lobe weight, and validates the piecewise LUT/polynomial/spline
evaluator proposed in the certified-BSDF extension plan.

Reproduce: `python3 scripts/lobe-error/joint_envelope.py` (numpy + mpmath, ~10 s).

## 1. The divergence is an artifact of factorwise relative error

The 2026-11-21 blocker was recorded precisely: the compiled error envelope
`C/oh² · G2 · F` is not integrable against the visible-normal measure (near grazing the
measure density scales like `oh`, so `C/oh²` gives a logarithmic divergence), and the
per-factor bounds grow like `1/oh` (dot products), `1/nl` (Snell Jacobian) and `1/Δ`
(Fresnel near the critical angle, `Δ = 1 − η²(1 − c²)`).

Each of those factors is bounded *through a division by a small denominator*:
`dotErr/ohmin`, `errT/Δ`, `E/a²` in `scripts/lobe-error/chain.py`. A relative-error
calculus (`rel_mul`, `rel_div`) must introduce those divisions. But the quantity the
energy theorem consumes is the **absolute** error of the composed sample weight, and
the composed function has a bounded (or integrably singular) derivative. The divisions
are avoidable.

## 2. Slope-space identities (isotropic GGX, α > 0)

Let `h = (x,y,1)/√(1+s²)`, `s² = x²+y²` (half-vector slopes). Then

- `D(h) = α²(1+s²)² / (π(α²+s²)²)`, and the cos-projected slope density is
  `p(x,y) = D(h)·h_z³·(1+s²)^{3/2} = D(h)·h_z/(1+s²) = α² / (π(α²+s²)²)`.
  In normalized slopes `u = x/α, w = y/α`: **`p(u,w) = 1/(π(1+u²+w²)²)` — α-universal.**
  The radial marginal is `q(r) = 2r/(1+r²)²`, `r = √(u²+w²)`, also α-universal.
- Smith masking (height-correlated): with `x_v = α tan θ_v = α√(1−μ_v²)/μ_v`,
  `Λ_v = (√(1+x_v²) − 1)/2 = x_v² / (2(1+√(1+x_v²)))` — the second form has no
  cancellation at small `x_v`. The repo's `G = 2μ_vμ_l/(μ_v ll + μ_l lv)` equals
  `1/(1+Λ_v+Λ_l)`, so with `G1 = 1/(1+Λ_v)`:

      R := G2/G1 = (1 + Λ_v) / (1 + Λ_v + Λ_l).

- VNDF sampling (`bsdf.c:sample_conductor_vndf`) samples `h` from
  `p_v(h) = D(h) G1(v) (v·h)/μ_v`; the reflection Jacobian is `dω_l = 4(v·h) dω_h`,
  giving `pdf(l) = D(h)G1(v)/(4μ_v)`. Hence the estimator weights are exactly

      W_R = F(c) · R,    W_T = (1 − F(c)) · R,    c = v·h,

  and `W_R + W_T = R`. These are the integrands of `certify-albedo.py`'s `E = ∫_VNDF R dm`.

## 3. Joint envelope — the three lemmas

**Lemma A (mask ratio is Lipschitz in the view cosines).**
`∂R/∂Λ_v = Λ_l/B²`, `∂R/∂Λ_l = −A/B²` with `A = 1+Λ_v`, `B = 1+Λ_v+Λ_l`.
From `dΛ/dμ = −α²/(2μ³√(1+x²))` and `x = α√(1−μ²)/μ`:

    |∂R/∂μ_v| ≤ 2 Λ_l / α,        |∂R/∂μ_l| ≤ μ_v / μ_l²        (μ_v, μ_l > 0).

At grazing view `Λ_v ~ α/(2μ_v)` and `Λ_l/B² ~ 4Λ_lμ_v²/α²`, which cancels the
`1/μ_v²` growth of `dΛ_v/dμ_v`; the `1/oh` blowup never appears. On a certified cell
with `μ_v, μ_l ≥ μ_min` and `α ≥ α_min` the Lipschitz constants are finite and explicit.

**Lemma B (entering Fresnel is Lipschitz).** For `η < 1` (entering), `t ≥ √(1−η²) > 0`;
`rs = (ηc−t)/(ηc+t)`, `rp = (c−ηt)/(c+ηt)` and `1−F = 2ηct(1/A²+1/B²)` have bounded
derivatives on `c ∈ [0,1]` with a constant `C_F(η) = O(1/(1−η²))`. Combined with Lemma A
and the measured input rounding `|δc| ≲ 1.4u`, the joint weight error is `O(u)`.

**Lemma C (the exiting Holder point is integrable).** For `η > 1`, TIR occurs at
`c < c_crit = √(1−1/η²)` where `F = 1` exactly. At the boundary
`Δ = 1−η²(1−c²) ≈ 2η²c_crit(c−c_crit)`, so `t ~ η√(2c_crit)√(c−c_crit)` and
`1−F ~ C t` is **Hölder-1/2**, not Lipschitz: `|d(1−F)/dc| ~ C/√Δ`. But the envelope is
integrable:

    ∫_{c_crit}^1 dc/√(1−η²(1−c²)) = arccosh(η/√(η²−1))/η = 0.536479  (η = 1.5),

so the *albedo-level* error from the sliver is `O(u · 0.536) ≈ 3.2e-8`, versus the
`1.5e-3` reserve. The factorwise chain's `1/Δ` (from the *relative* error of `t`) is
what made the envelope non-integrable; the absolute error of `1−F` has only `1/√Δ`.

**Consequence.** The "singular-envelope analytic blocker" of
`binary32-lobe-error-2026-11-20.md` is a relative-error artifact. An absolute/joint
formulation removes it: no UV-partition grind, no O(1/N) enclosure convergence, no
unproved bad-set mass hypothesis is needed for the envelope itself. What remains is to
prove Lemmas A–C in Lean (they are statements about rational functions and square roots
on rational boxes) and to assemble them with the already-proved
`LobeErrorIntegral.integral_float_error`.

## 4. Numerical checks

### 4.1 Joint weight error under binary32 inputs

Exact weights evaluated at the sampled float32 direction (60-digit reference) vs the
float32 direct evaluation, over α ∈ {0.09, 0.3, 0.707, 1}, μ_v ∈ {1/16, 1/8, 1/4, 1/2,
0.9}, 1200 random directions per IOR:

| IOR | max \|δW_R\| | max \|δW_T\| | /u | max \|δc\|/u |
|---|---|---|---|---|
| η = 2/3 (enter 1.5) | 1.49e-7 | 1.42e-7 | 2.5 | 1.37 |
| η = 5/8 (enter 1.6) | 1.97e-7 | 1.70e-7 | 3.3 | 1.35 |
| η = 3/2 (exit 1.5) | 4.38e-5 | 4.38e-5 | 734 | 1.34 |
| η = 8/5 (exit 1.6) | 3.88e-5 | 3.87e-5 | 650 | 1.39 |

Entering: the composed weight error is a few ulps — Lemma B confirmed. Exiting: the
*direct* `sqrt`-Fresnel formula still has a 650–734u worst case, located in the
Δ-sliver near the critical angle (the pointwise `u·|d(1−F)/dc|` reaches 1.3e-3 at
Δ ≈ 6e-8). Lemma C shows that sliver carries O(u) measure; the surrogate below also
removes the need to evaluate `t` there.

The Hölder derivative growth was measured directly: `|d(1−F)/dc|` rises from 17.4 at
Δ=1e-2 to 2.17e4 at Δ=6e-8 — roughly `Δ^{-0.7}`, integrable.

### 4.2 Piecewise surrogate feasibility

Chebyshev pieces fitted in binary64, then evaluated with **binary32 coefficients and
binary32 Horner**; error is `max|y−ref| / max|ref|` over the piece (functions vanish at
endpoints, so a pointwise relative metric is meaningless). Target per piece: 2⁻¹² =
2.44e-4.

| piece | ranges | degree | worst binary32 error |
|---|---|---|---|
| `Λ~(x)=x²/(2(1+√(1+x²)))` | [0,1], [1,4] | 6 | 1.0e-5 |
| `Λ~` tail `x/2−1/2+r(t)/x`, t=1/x | x ≥ 4 | 6 | 1.7e-7 |
| projected GGX radial `q(r)=2r/(1+r²)²` | [0,1], [1,4] | 8 | 1.7e-4 |
| `q` tail in 1/r | r ≥ 4 | 6 | 2.5e-7 |
| `F(c; η=2/3)` interior | 3 pieces on [0,1] | 6 | 5.5e-6 |
| `F(c; η=3/2)` non-TIR interior | [c_crit+0.05,0.9], [0.9,1] | 6 | 9.5e-5 |
| `1−F` Δ-band, `c = c_crit+q²` | q ∈ [0,√0.05] | 6 | 5.9e-5 |
| `F(c; η=8/5)` non-TIR interior | [c_crit+0.05,0.9], [0.9,1] | 6 | 1.5e-5 |

Every piece meets the 2⁻¹² target in binary32. The q-parametrization is jointly stable:
the error of `q` from the cancellation in `c−c_crit` grows like `1/q`, but `1−F` vanishes
linearly in `q`, so the product stays bounded; the remaining √u sliver is covered by
Lemma C's measure argument.

## 5. Budget ledger (unchanged from the extension plan)

- LUT quantization (binary32 `E_up`): ~2⁻²⁴.
- Piece approximation: ≤ 2⁻¹² per factor, three factors ≈ 7.4e-4 (aligns with the
  already-proved 1/2000 Fresnel, 1/10000 mask and 1/1600 product constants).
- Binary32 evaluation rounding: ≤ ~6 ops × 2⁻²⁴ per piece via the existing `Fl` bridge.
- Final scale rounding: 2⁻²⁴.
- **Total ≈ 1.05e-3 < 1.5e-3 reserve.** The Δ-band piece removes the exiting n=1.6
  near-normal corner's `1/Δ` driver (previously ~2.7e-3).

## 6. Remaining obligations before P2/P3

1. Prove Lemmas A–C in Lean (rational/sqrt interval bounds over certified boxes);
   instantiate `LobeErrorIntegral.integral_float_error` with the joint envelope.
2. Prove the piecewise assembly lemma (sum of per-piece bounds over the range partition).
3. Prove the q-parametrization stability and the exact clamp `F = 1` on TIR.
4. Separate obligation (not an energy error): the float32 VNDF map perturbs the sampling
   measure. Measured worst |c_float_map − c_exact_map| ≈ 154u (different sampled
   directions); certifying the pushforward of the cap-input measure under binary32
   remains open and is **not** claimed here.
5. Then replace the `herr` hypothesis of `sampling_energy_alpha015_measured` with the
   proved per-cell budget; keep the old theorem as the legacy documentation trail.
