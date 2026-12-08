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
| `RendererResponse.lean` | Renderer sample formula equals the spec closure response and is nonnegative; `SpecRefraction` (`sin θ_t = sin θ_o/η`, PBRSpec L2457) derives `cos θ_t > 0` (`hairRendererResponse_nonneg_spec`); `SpecAzimuthal` (`sin γ_o = η' sin γ_t`, L2420-2423) derives `cos γ_t > 0`, so `hairRendererResponse_nonneg_spec_full` assumes neither refraction cosine |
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
| `I0Riccati.lean` | Riccati calculus (plan: `doc/validation/hair-riccati-plan.md`, M1): `r = I₁/I₀`, `r' = 1 - r/z - r²`; three-term asymptote `hairAsym3` with derivative `hairAsym3Deriv`; exact defect `hairRicDelta = 13/(16z⁵)+33/(512z⁶)+25/(512z⁷)+625/(16384z⁸) > 0`; `ρ = a - r = (A - log I₀)'` satisfies `ρ' = δ - (1/z+2a)ρ + ρ²` (`hasDerivAt_hairRicRho`) |
| `I0RiccatiBarrier.lean` | M2: `K = 5/(4z⁵)` is a strict supersolution on `z ≥ 4` (`hairRicK_strict`); `0` is a strict subsolution (`hairRicDelta_pos`) |
| `I0SeriesI1.lean` | M3a: `I₁ = ∑ₙ besselI0TermDeriv z n` by termwise differentiation of the `I₀` series (`hasDerivAt_hairBesselI0_tsum`, `hairBesselI1_eq_tsum`) |
| `I0RiccatiInit.lean` | M3b: partial-sum-plus-geometric-tail lemma (`tsum_le_partial_add_tail`), rational enclosures `I₀(4) ∈ [11.301, 11.302]`, `I₁(4) ∈ [9.759, 9.760]`, and the initial data `0 ≤ ρ(4) ≤ K(4)` (`hairRicRho_four_bounds`) |
| `I0RiccatiBound.lean` | M4: barrier comparison on `[4,∞)` (`image_le_of_deriv_right_lt_deriv_boundary'`): `0 ≤ ρ ≤ 5/(4z⁵)` (`hairRicRho_bounds`); `hairRicResid = A - log I₀` is monotone on `[4,∞)` and `hairRicResid_increment_le : R(Z) - R(z) ≤ 5/(16z⁴) - 5/(16Z⁴)` |
| `I0RiccatiLimit.lean` | M5: `J → 1` (explicit `|J-1| ≤ hairJDevBound` from the upper/lower Laplace cores with `z`-dependent constants), `log J → 0`, `hairRicResid → 0`; then `-5/(16z⁴) ≤ R ≤ 0` on `[4,∞)` and **`logI0_asymptotic_three_term_bound : |A₃(z) - log I₀(z)| ≤ 5/(16z⁴)` for `z ≥ 4`** (`≈ 1.2e-3` at `z = 4`) |
| `I0RiccatiSharp4.lean` | `R = A₃ − log I₀` is ≤ 0 and monotone on `[4,∞)`, so `|R(z)| ≤ |R(4)|`; a 16-term `I₀(4)` enclosure gives **`logI0_asymptotic_three_term_bound_sharp : |A₃(z) − log I₀(z)| ≤ 886·10⁻⁶`** for `z ≥ 4` (true `8.850e-4`) |
| `LogI0RiccatiFast.lean` | M6: `hairLogI0Fast3` (three-term asymptote for `z > 4`, exact otherwise; matches `fast_log_i0`), `hairLogI0Fast3_error : ≤ 886·10⁻⁶` for every `z`, `hairMp_fast_branch3_error` (kernel error `exp(886·10⁻⁶+1/128)-1`) and `hairMp_fast_branch3_error_one_percent` (`≤ 1 %`, no measured input) |
| `LogSinhSharp.lean` | `log_sinh_asymptotic_error_sharp : \|y - log 2 - log sinh y\| ≤ 1/2900` for `y ≥ 4` (true `3.355e-4`; was `1/128`), `hairMp_log_error_sinh_sharp`, and the end-to-end `hairMp_fast_branch3_error_sharp` (kernel error `exp(886·10⁻⁶+1/2900)-1 ≈ 0.123 %`) with `hairMp_fast_branch3_error_sharp_div_800` (`≤ hairMp/800`) |
| `I0Laplace.lean` | Laplace-method facts the Riccati limit needs: `J(z)=I₀(z)√(2πz)e^{-z}`, Gaussian moments, and the `z`-uniform upper/lower cores (consolidated from the former `I0LaplaceGaussian*` chain) |
| `I0IntegralRepresentation.lean` | `I₀(z) = (1/2π)∫_{−π}^{π} e^{z cos θ} dθ` via termwise integration and cosine moments |
| `I0AdditionZero.lean` | normal-incidence addition case `∫_{−1}^{1} I₀(b√(1−s²)) ds = 2 sinh b / b` |
| `I0BesselODE.lean` | `I₀'' + I₀'/z = I₀` from the integral representation, and the `I₁' = I₀ − I₁/z` recurrence |
| `I0AdditionF.lean` | `F(a,b)=∫e^{−as}I₀(b√(1−s²))`, `F_a`/`F_b`, `|I₁| ≤ e^{|z|}`, and the PDE `a F_b = b F_a` |
| `I0Addition.lean` | The general addition identity `F(a,b)=2 sinh √(a²+b²)/√(a²+b²)` via the radial argument |
| `I0AdditionTheta.lean` | Angle form `∫ cos θ e^{−sᵢ sinθ/v} I₀(cᵢ cosθ/v) dθ = 2v sinh(1/v)` |
| `LutCertData.lean`, `LutCert.lean` | All 513 stored `exp(-x)` LUT nodes within `1e-10` of `exp(-k/64)` (`lut_node_cert`), checked by one `decide +kernel` fixed-point walk; `expLutStored_error_le`: the stored-table LUT is within `1/128 + 1e-10` of `exp(-x)` on `[0,8]`; `hairLogistic_expLutStored_error` carries it through the trimmed logistic (`(1/128 + 1e-10)/s`). Data from `scripts/gen-hair-lut-cert.py` |
| `LutCertSharp.lean` | Second-order chord bound `0 ≤ chord − e^{-x} ≤ 145/4718592` per cell (`exp_chord_cell_sharp`), so the stored table is within `31·10⁻⁶` of `exp(-x)` on `[0,8]` (`expLutStored_error_sharp`, empirical `3.026e-5`); logistic error `31·10⁻⁶/s` (`hairLogistic_expLutStored_error_sharp`) |
| `FastResponse.lean` | Models `fast_exp_neg` (`hairFastExpNeg`: table on `|x|<8`, `0` beyond) with error `31·10⁻⁶` on the table and `34·10⁻⁵` everywhere, range `[0,1]`; fast transmittance and azimuth errors (`hairFastTransmittance_error*`, `hairNpFast_error*`: `31·10⁻⁶/(s'·trim)`); four-lobe assembly with `M/800` longitudinal error (`hairResponse_fast_error`) |
| `SamplerDensity.lean` | Incident-side marginal used by renderer samplers: `M_p` symmetric (`hairMp_symm`); `θ' ↦ M_p(θ',θ_o) cos θ'` is a unit density (`hairIncidentDensity_integral_one`); with cuticle tilt the translate is a unit density on `[-π/2-s, π/2-s]` and the sampler's kept mass on `[-π/2, π/2-s]` is `≤ 1` (`hairIncidentDensity_kept_le_one`), matching LightRT `chiangPdf` |
| `TiltExcess.lean` | Cuticle tilt breaks incident-side normalization: at grazing exit `θ_o = π/2`, `v = 1/4`, tilt `s = -π/2` the incident-side albedo `∫ M_p(θ_i+s, θ_o) cos θ_i dθ_i > 1` (`hairIncidentAlbedo_tilt_gt_one`; window `|θ_i| ≤ 1/2` lower bound and `√e < 2`) |
| `TiltExcessModerate.lean` | Tilt excess at a realistic setting: `TT` lobe, `α = 3/20`, `v = 1/100`, `θ_o = 1`; window `[-3/2, -1/2]` carries mass `≥ 1 - 600e⁻¹²` (tails via `I₀ ≤ eˣ`) and `cos(u+α) ≥ (21/20) cos u` there, so the albedo `> 1.04` (`hairIncidentAlbedo_tilt_moderate_gt_one`) |
| `FastResponseConcrete.lean` | Fast four-lobe response error with every fast factor the fast kernel's own definition (`hairFastTransmittance`, `hairNpFast`, `hairMpFast`); all hypotheses of `hairResponse_fast_error` discharged (`hairResponse_fast_concrete`) |
| `FastResponseSample.lean` | `hairResponse_fast_concrete` at a concrete sample (cfg5 Fresnel, `v = 1/4`, `s = 1`); `B = 41/10` via `hairMp_le_unit`, `G`, `γ` proved: error `≤ 8/100` (`hairResponse_fast_sample`) |
| `TiltQ.lean`, `TiltCell.lean`, `TiltGrid.lean`, `TiltConst.lean` | Rational `exp`/`I₀`/`sin`/`cos` enclosures and certified Riemann sums of a tilted lobe in `t = tan(u/2)` (`tiltAlbedo_halfAngle` in `TiltFurnace.lean`) |
| `TiltFurnaceData.lean`, `TiltFurnaceChunks.lean` | Configuration-5 lobe constants and the `decide +kernel` chunk certificates (50 cells each) |
| `TiltFurnaceRenderer.lean` | White furnace at LightRT configuration 5 in `(1.10, 1.12)` (`hairWhiteFurnace_tilt_cfg5`; renderer `1.109955`) |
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
lake env lean Audit/HairAxioms.lean   # 720 theorems, allowed axioms only
cd ..
ctest --test-dir build -R 'hair' --output-on-failure
```

The fast BSDF error budget and drift gates are
`tests/hair_fast_compare.py` and `scripts/gen-hair-fast-table.py --check`.

## Resolved gaps


- The exact `I₀` addition identity is **proved** (`I0Addition.lean`,
  `I0AdditionTheta.lean`), and `HairLongitudinalNormalized` is **constructed**
  from `0 < hairSampleV q p` (`ConcreteEnergy.lean`). Note that the normalized
  density carries the `max 0 (cos θ)` Jacobian: the unweighted
  `∫ M_p dθ` is not 1. See
  `doc/validation/hair-i0-normalization.md`.

## Remaining scope

- The fast kernel's `exp` LUT (stored nodes included), logistic error
  propagation, `sinh` log-asymptotic, log-domain composition, four-lobe response
  assembly and the `log I₀` asymptotic (`≤ 886·10⁻⁶`, true `8.850e-4`) are all
  proved bounds. `materialx/hair/1.0/hair_fast_table.json` is labelled `certified`:
  `LutCert.lean` proves the nodes and `LutCertSharp.lean` the second-order table
  error `≤ 31·10⁻⁶` (`expLutStored_error_sharp`; Lipschitz bound was `1/128`).
- `scripts/check-hair-analytic-identities.py` (50-digit `mpmath`) independently
  certifies the addition identity (residual `3.8e-50`), the `log I₀` bound
  (`8.850067e-4 ≤ 886e-6`) and the attenuation bound; it is a numerical
  cross-check of the Lean theorems, not a proof source.
- No native LightRT/LightUSD hair path was added; LightUSD had unrelated
  uncommitted work during this effort.
