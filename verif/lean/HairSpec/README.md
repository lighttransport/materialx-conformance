# HairSpec — Lean formalization of the MaterialX Chiang hair BSDF

This library formalizes the native MaterialX 1.39 `chiang_hair_bsdf` (PBRSpec
L797-831, L2379-2477). It **imports and reuses** `MtlxSpec.Bsdf` but never edits
any `MtlxSpec` source or its umbrella root. All theorems are axiom-clean
(only `Classical.choice`, `Quot.sound`, `propext`).

## Modules

| Module | Content |
|---|---|
| `Basic.lean` | fiber angles, effective IOR, cuticle remap, lobe index |
| `Longitudinal.lean` | `I₀` series, positivity, monotonicity, `1 ≤ I₀ ≤ e^x`, bounds |
| `Azimuthal.lean` | trimmed logistic `N_p`, uniform `N_TRRT+`, normalization |
| `Attenuation.lean` | four `A_p` factors, telescoping sum, energy and monotonicity |
| `Absorption.lean` | melanin/color utility-node equations and positivity |
| `Roughness.lean` | artist-facing variance/scale fits and bounds |
| `Bsdf.lean` | four-lobe `MtlxSpec.Bsdf`, nonnegative response, opacity |
| `Wrap.lean` | `wrap_angle`, wrapped `N_p` and its normalization on `[-π,π)` |
| `Fresnel.lean` | `0 ≤ F ≤ 1` for physical IOR and incidence cosine |
| `RendererDomain.lean` | Physical conditions (`η ≥ 1`, positive absorption/cosines) implying `0 < 1 − F·T` for the renderer's TRRT+ lobe, plus the energy bound without an explicit `hDen` |
| `PhysicalEnergyNoDen.lean` | Weighted and physical-measure energy bounds with the TRRT+ denominator discharged |
| `DensityNonneg.lean` | Pointwise nonnegativity of longitudinal and four-lobe energy densities from physical inputs |
| `IntegrableWeight.lean` | `|cos θ| ≤ 1` preserves integrability; energy bounds needing only `hf` |
| `EnergyIntegrable.lean` | Integrability of the four-lobe density from continuity/Fubini; energy bounds from physical inputs alone |
| `RendererResponse.lean` | Renderer sample formula equals the spec closure response and is nonnegative |
| `WrappedBridge.lean` | Wrapped azimuth lobe equals `hairNp` on the fundamental window and is normalized on `azimuthMeasure` |
| `WrappedEnergy.lean` | Wrapped azimuth lobe as a unit density and the corresponding four-lobe energy bound |
| `Energy.lean` | abstract product-domain energy via `integral_prod_mul` |
| `ConcreteEnergy.lean` | concrete longitudinal/azimuthal unit densities |
| `MeasureConnection.lean` | cosθ-weighted physical measure energy bound |
| `TRRTDomain.lean` | `F·T = 1` singularity convention and total energy bound |
| `ExtContract.lean` | EXT-002 `albedo_upper`/`error_budget` certificate |
| `I0Bound.lean` | rigorous pointwise fallback bound for the longitudinal kernel |
| `I0IntegralBound.lean` | measurability, two-sided bounds, improved `2e^{2/v}` small-`v` bound, bracket |
| `PhysicalMeasure.lean` | `cos θ`-weighted BCSDF measure, `max`-free density, total mass `4π`, and `cos`-weighted energy bound |
| `FastRigor.lean` | LUT bounds (`h/2`, node `δ`, domain `δ + 1/128`), logistic propagation, and `sinh` log-asymptotic error |
| `FastLogError.lean` | exact log form of `M_p` and log-error composition `exp(ε₁+ε₂)-1` for the fast kernel |
| `ResponseRigor.lean` | attenuation `ε(3+3/c²)` bound and four-lobe response error assembly |
| `LogI0Asymptotic.lean` | rigorous (loose) `log I₀` asymptotic `≤ 10` and unconditional kernel bound |
| `LogI0Tight.lean` | Strictly tighter proved log-I0 error bound (≤8 for z ≥ 16) |
| `LogI0UpperSharp.lean` | Upper side of log-I0 asymptotic sharpened to 1/2 for z ≥ 16 |
| `I0LaplaceLower.lean` | Laplace-method lower bound and two-sided residual ≤2 for z ≥ 16 |
| `I0LaplaceSharp.lean` | Refined Laplace lower error 3/4 and two-sided residual 4/5 |
| `I0LaplaceGaussian.lean` | Gaussian tail/interval bounds `99/100 ≤ J(z) ≤ 21/20` and two-sided residual `≤ 1/20` for z ≥ 16 |
| `LogI0GaussianFast.lean` | Feeds the `1/20` log-I0 residual into the fast kernel: unconditional error `exp(1/20+1/128)-1` |
| `I0LaplaceGaussianMedium.lean` | Tangent/constant tail split extends the bounds: residual `≤ 1/5` for z ≥ 4 and `≤ 1/20` for z ≥ 11 |
| `I0LaplaceGaussianSharp.lean` | Gaussian moments `∫ x^{2k} e^{-bx²}` (2nd/4th/8th) via an FTC recurrence, for the corrected Laplace expansion |
| `I0LaplaceGaussianSharp2.lean` | Quartic `1-cos` expansion + moments: `J(z) ≤ 1+1/(8z)+1/(5z²)+1/5000` and a `1/4000` lower bound, so the plain residual is `≤ 1/100` for z ≥ 16; sextic `cos` bound, `J ≥ 1+1/(8z)-1/1500`, and the corrected residual `≤ 1/1000` (and `≤ 1/1400 + 1/(5z²)`) for z ≥ 16; the `*_core` lemmas take only `0 < z` plus tail estimates, and the `*_eight` variants extend the bounds to z ≥ 8 (`J ≥ 1+1/(8z)-1/50`, `J ≤ 1+1/(8z)+1/(5z²)+1/70`, corrected residual `≤ 1/40`, plain residual `≤ 1/20`) |
| `I0LaplaceGaussianFour.lean` | Window `[-2,2]` version down to z ≥ 4: `J ≥ 1+1/(8z)-1/300`, `J ≤ 1+1/(8z)+3/(5z²)+1/90`, corrected residual `≤ 1/20`, plain residual `≤ 1/11` (previously `1/5`) |
| `I0LaplaceGaussianZ2.lean` | `z ≥ 2` tail estimates on top of the window-`[-2,2]` cores: `J ≥ 1+1/(8z)-1/19`, `J ≤ 1+1/(8z)+3/(5z²)+1/11`, corrected residual `≤ 1/4`, plain residual `≤ 1/3` |
| `LogI0GaussianFastTight.lean` | Fast-kernel error from the sharpened residuals: `exp(1/100+1/128)-1` (plain) and `exp(1/1000+1/128)-1 ≈ 0.88 %` (corrected asymptote), z ≥ 16; `exp(1/40+1/128)-1 ≈ 3.3 %` for z ≥ 8 |
| `FastKernelBranch.lean` | `hairLogI0Fast` (corrected asymptote for `z > 4`, exact `log I₀` otherwise; mirrors `fast_mp`): `|hairLogI0Fast z − log I₀ z| ≤ 1/20` for all `z`, and end-to-end kernel error `exp(1/20+1/128)-1` (`hairMp_fast_branch_error`) |
| `I0Riccati.lean` | Riccati calculus (plan: `doc/validation/hair-riccati-plan-2026-12-01.md`, M1): `r = I₁/I₀`, `r' = 1 - r/z - r²`; three-term asymptote `hairAsym3` with derivative `hairAsym3Deriv`; exact defect `hairRicDelta = 13/(16z⁵)+33/(512z⁶)+25/(512z⁷)+625/(16384z⁸) > 0`; `ρ = a - r = (A - log I₀)'` satisfies `ρ' = δ - (1/z+2a)ρ + ρ²` (`hasDerivAt_hairRicRho`) |
| `I0RiccatiBarrier.lean` | M2: `K = 5/(4z⁵)` is a strict supersolution on `z ≥ 4` (`hairRicK_strict`); `0` is a strict subsolution (`hairRicDelta_pos`) |
| `I0SeriesI1.lean` | M3a: `I₁ = ∑ₙ besselI0TermDeriv z n` by termwise differentiation of the `I₀` series (`hasDerivAt_hairBesselI0_tsum`, `hairBesselI1_eq_tsum`) |
| `I0RiccatiInit.lean` | M3b: partial-sum-plus-geometric-tail lemma (`tsum_le_partial_add_tail`), rational enclosures `I₀(4) ∈ [11.301, 11.302]`, `I₁(4) ∈ [9.759, 9.760]`, and the initial data `0 ≤ ρ(4) ≤ K(4)` (`hairRicRho_four_bounds`) |
| `I0RiccatiBound.lean` | M4: barrier comparison on `[4,∞)` (`image_le_of_deriv_right_lt_deriv_boundary'`): `0 ≤ ρ ≤ 5/(4z⁵)` (`hairRicRho_bounds`); `hairRicResid = A - log I₀` is monotone on `[4,∞)` and `hairRicResid_increment_le : R(Z) - R(z) ≤ 5/(16z⁴) - 5/(16Z⁴)` |
| `I0RiccatiLimit.lean` | M5: `J → 1` (explicit `|J-1| ≤ hairJDevBound` from the upper/lower Laplace cores with `z`-dependent constants), `log J → 0`, `hairRicResid → 0`; then `-5/(16z⁴) ≤ R ≤ 0` on `[4,∞)` and **`logI0_asymptotic_three_term_bound : |A₃(z) - log I₀(z)| ≤ 5/(16z⁴)` for `z ≥ 4`** (`≈ 1.2e-3` at `z = 4`) |
| `LogI0RiccatiFast.lean` | M6: `hairLogI0Fast3` (three-term asymptote for `z > 4`, exact otherwise; matches `fast_log_i0`), `hairLogI0Fast3_error : ≤ 5/4096` for every `z`, `hairMp_fast_branch3_error` (kernel error `exp(5/4096+1/128)-1`) and `hairMp_fast_branch3_error_one_percent` (`≤ 1 %`, no measured input) |
| `LogSinhSharp.lean` | `log_sinh_asymptotic_error_sharp : \|y - log 2 - log sinh y\| ≤ 1/2900` for `y ≥ 4` (true `3.355e-4`; was `1/128`), `hairMp_log_error_sinh_sharp`, and the end-to-end `hairMp_fast_branch3_error_sharp` (kernel error `exp(5/4096+1/2900)-1 ≈ 0.157 %`) with `hairMp_fast_branch3_error_sharp_div_600` (`≤ hairMp/600`) |
| `I0IntegralRepresentation.lean` | `I₀(z) = (1/2π)∫_{−π}^{π} e^{z cos θ} dθ` via termwise integration and cosine moments |
| `I0AdditionZero.lean` | normal-incidence addition case `∫_{−1}^{1} I₀(b√(1−s²)) ds = 2 sinh b / b` |
| `I0BesselODE.lean` | `I₀'' + I₀'/z = I₀` from the integral representation, and the `I₁' = I₀ − I₁/z` recurrence |
| `I0AdditionF.lean` | `F(a,b)=∫e^{−as}I₀(b√(1−s²))`, `F_a`/`F_b`, `|I₁| ≤ e^{|z|}`, and the PDE `a F_b = b F_a` |
| `I0Addition.lean` | The general addition identity `F(a,b)=2 sinh √(a²+b²)/√(a²+b²)` via the radial argument |
| `I0AdditionTheta.lean` | Angle form `∫ cos θ e^{−sᵢ sinθ/v} I₀(cᵢ cosθ/v) dθ = 2v sinh(1/v)` |
| `Test.lean` | runtime Float checks, including fast-kernel parity |
| `Reference.lean` | exact Float BCSDF oracle used by the Python parity gate |

The fast BSDF is currently validated in Python (`tests/hair_fast_compare.py`);
its Lean-side parity checks live in `Test.lean`.

## Running the gates

```sh
cd verif/lean
lake build HairSpec mtlxspec-hair-test mtlxspec-hair-reference
lake exe mtlxspec-hair-test           # 33/33 runtime checks
lake exe mtlxspec-hair-reference      # exact Float reference table
lake env lean Audit/HairAxioms.lean   # 1346 theorems, allowed axioms only
cd ..
ctest --test-dir build -R 'hair' --output-on-failure
```

The fast BSDF error budget and drift gates are
`tests/hair_fast_compare.py` and `scripts/gen-hair-fast-table.py --check`.

## Resolved gaps

| `LutNodeCertCommon.lean`, `LutNodeCert0..5.lean` | All 513 fitted `exp(-x)` LUT nodes certified in Lean to `1e-10` of the exact exponential |

- The exact `I₀` addition identity is **proved** (`I0Addition.lean`,
  `I0AdditionTheta.lean`), and `HairLongitudinalNormalized` is **constructed**
  from `0 < hairSampleV q p` (`ConcreteEnergy.lean`). Note that the normalized
  density carries the `max 0 (cos θ)` Jacobian: the unweighted
  `∫ M_p dθ` is not 1. See
  `doc/validation/hair-i0-normalization-status-2026-11-27.md`.

## Remaining scope

- The fast kernel's `exp` LUT, logistic error propagation, `sinh` log-asymptotic,
  log-domain composition, four-lobe response assembly and the `log I₀`
  asymptotic (loose `≤ 10`, `LogI0Asymptotic.lean`) are proved bounds. The
  measured `≈1.9e-3` `log I₀` error remains the practical value; the table is
  explicitly labeled `fitted-non-rigorous`.
- `scripts/check-hair-analytic-identities.py` (50-digit `mpmath`) independently
  certifies the addition identity (residual `3.8e-50`), the `log I₀` bound
  (`1.902259e-3 ≤ 2e-3`) and the attenuation bound; it is a numerical
  cross-check of the Lean theorems, not a proof source.
- No native LightRT/LightUSD hair path was added; LightUSD had unrelated
  uncommitted work during this effort.
