# EXT-004 — spectral LightBSDF (`lightbsdf_spectral_surface`)

Status: local draft, unsent. Definitions: `materialx/lighttransport/1.0/lightbsdf_spectral.mtlx`.
Normative semantics: `doc/design/lightbsdf-spectral.md`. Lean: `MtlxSpec.LightBsdfSpectral`
(`verif/lean/MtlxSpec/Extension/LightBsdfSpectral.lean`) and `MtlxSpec.LightBsdfSpectral` curve and
sampling lemmas (`.../LightBsdfSpectralCurve.lean`). Reference implementation: LightRT
`examples/mtlxrender/lightbsdf_spectral.h`.

## Request

A spectral variant of EXT-003 for MaterialX renderers: a `spectrum8` type (eight cosine-basis
coefficients over 380-780 nm) and a `spectrum_curve` type (knots with a linear, held or Hermite
mode per segment, for peaky spectra and band-cut filters), colour inputs of either type, a Sellmeier index for the specular
and coat interfaces, and optional fluorescence of the diffuse and subsurface lobes.

## Claims and their status

| Claim | Where | Status |
|---|---|---|
| Every wavelength has directional albedo in [0,1] (no fluorescence) | `spectral_energy`, `spectral_energy_certified` | proved |
| Without dispersion a channel depends only on its own wavelength | `lane_independent` | proved |
| Any Sellmeier coefficients give an index in [1.05, 3] after the model's clamp | `sellmeier_lane_index_valid` | proved |
| spectrum8 mixing is exact and keeps valid series valid | `s8Eval_mix`, `s8Mix_valid` | proved |
| Fluorescence never increases total energy | `fluor_total_energy` | proved (finite wavelength cells) |
| The per-wavelength bound fails with fluorescence | `fluor_pointwise_bound_fails` | proved (witness) |
| Eight terms reproduce measured reflectances | design doc, `scripts/spectral-basis-sweep.py` | measured, not proved |
| A linear segment and a Hermite segment with monotone tangents stay between their knot values | `segLinear_mem`, `segHermite_mem` | proved |
| The renderer's Fritsch-Butland tangents satisfy the monotone condition | `fbTangent_pos_le`, `fbTangent_neg_ge`, `tanOK_of_fb` | proved |
| A `spectrum_curve` with knots in [lo, hi] stays in [lo, hi]; with [0,1] the reflectance clamp does nothing | `evalSegs_mem`, `curveRefl_eq_eval` | proved |
| Curve colours keep the per-wavelength energy bound | `curve_base_energy` | proved |
| The wavelength density `0.8 q + 0.2 / n` is positive and sums to 1; `f / p` is unbiased for every integrand; a collapsed hero set keeps the estimate | `mix_pos`, `mix_sum`, `mix_unbiased`, `collapse_estimate` | proved (finite cells) |
| Fluorescence, spectral textures and curve colours render within their budgets; CUDA and HIP replay the host | design doc, `spectral_render_test`, `spectrum_var_kernel_test.cu` | measured, not proved |
| Indirect diffusion and wavelength-changing indirect fluorescence preserve energy and carry excitation across bounces | `spectral_render_test` (sections 12–14), design doc | measured: flat fluorescence within 0.5% of plain; indirect diffusion within 0.5%; blue mesh light excites red dye (red 0.2022 → 1.0310) |
| The path tracer's free flight, phase function, Fresnel split and exit lobe, and its glass, are unbiased or conserve energy, BSDF graphs, textured lamps and caustics from the lamps are sampled without bias (the last if the glass walk is reciprocal, which is only measured, and except for a bounded blur where they are seen in mirrors or glass), and no step reuses a random dimension (`spectral_pt`, hand-transcribed model) | `SpectralTransport`: `flight_unbiased`, `hg_mass`, `hg_inverse`, `fresnel_split`, `exitLobe_mass`, `boundary_reciprocal`, `hero_unbiased`, `surface_estimator`, `glass_estimator`, `glass_beer`, `abbe_fit`, `textured_light`, `layer_stacks`, `pick_unbiased`, `mix_surface`, `sheen_layer`, `aniso_compensation`, `hair_attenuation`, `caustic_split`, `mixture_unbiased`, `walk_adjoint`, `normal_choice`, `gather_average`, `gather_bias`, `iteration_unbiased`, `polished_symm`, `polish_mass`, `stepDims_nodup`, `graphDim_fresh`, `lightDims_nodup` | proved (real arithmetic) |
| The knot encoder meets its error budget; importance sampling lowers variance | design doc, `spectrum_var_test`, `spectral_render_test` | measured, not proved |
| The skin albedo (melanin, blood, oxygenation, epidermis) is in [0,1] and keeps the energy bound | `albedo_mem01`, `skin_energy` | proved |
| The skin albedo is non-increasing in blood and melanin (stated hypotheses) | `albedo_antitone_blood`, `albedo_antitone_melanin` | proved |
| Skin albedo limits (no epidermal absorption, non-absorbing and fully absorbing dermis, dark epidermis) | `albedo_tau_zero`, `albedo_u_zero`, `albedo_u_one`, `albedo_opaque` | proved |
| The closed-form skin model reproduces a two-layer Monte Carlo (held-out RMS 0.022, max 0.14) | design doc, `lightusd-assets/skin`, `lightbsdf_skin_test` | measured, not proved |
| The calibrated skin model matches measured skin (NIST forearm set, 50 held-out subjects) | design doc, `calibrate_nist.py` | measured: v3 (blood packaging) median RMS 0.012, max 0.023; v2 0.025 / 0.032; version 1 failed (0.055) |
| The NIST calibration transfers to other body sites and groups (ISSA, full archive 15,256 records, no refit, anchored kernel at roughness 0.3) | design doc, lightusd-assets `skin/reports/validate_issa.md` | measured: median RMS 0.0139, p90 0.0311, max 0.1014; 9/12 sites below NIST test p90 0.0186; light skin, ear lobe and palm worst; +0.054 mean bias at 740 nm, which follows the campaign (Chinese +0.050 vs +0.014; Caucasian +0.059 vs +0.030); model's own about +0.01 |
| A subcutaneous fat layer improves the fit | `skin/reports/structure_probe_packaged20.md` (20 subjects) | rejected: median RMS 0.0175 vs 0.0167 |
| With the other parameters fixed, one wavelength's albedo determines melanin and blood | `albedo_injective_melanin`, `albedo_injective_blood`, `fittedCoef_backscatter_strict` | proved |
| A fluorescent skin does not create energy (finite wavelength cells) | `skin_fluor_energy` | proved |
| The shipped skin model fits measured skin better than our reconstruction of arXiv:2201.10695 | `rank_models_mc_decadic.md` (direct MC fits, 8 NIST test subjects, decadic minor-pigment extinction) | measured: median RMS 0.016 vs 0.039, max 0.027 vs 0.060, better on 7/8 |
| Blood packaging never increases blood absorption and keeps it increasing | `packed_le`, `packed_nonneg`, `packed_strictMono` | proved (over ℝ) |
| The binary32 skin closed form (`lbs_skin_albedo_tv`, standard rounding model, with or without FMA contraction) is within 74 u (4.4e-6) of the exact albedo | `skin_float_error` | proved |
| The skin albedo moves by at most `1/(1-e)^6 - 1/(1+e)^6 + (R0 (1+K1+2K2) + 2B) dv` for a relative error `e` of `tau` and an error `dv` of `v`; with the measured input errors the whole computed albedo is within 2e-5 | `skin_input_error`, `skin_total_error`, `skin_total_error_shipped` | proved |
| The computed `tau` and `v` (`lbs_skin_tv`) are within 1.6e-6 and 8.1e-6 relative of the exact ones, and the whole computed skin albedo within 5e-5 of the exact model | `tau_rel`, `v_rel`, `pk_rel`, `sqrt_rel`, `skin_pipeline_error` | proved from the libm factor bounds, which `skin_exhaustive` checks at every float input (8.6e-7; packaging 1.0e-7) |
| The compiled anchoring, strip pass, coat pass and interface F0 (binary32, no contraction) are within 2.9e-4, 2.7e-4, 2.8e-4 and 3.3e-6 of the exact models; the anchoring takes the float coefficients as given | `anchored32_error`, `stripPass32_error`, `coat32_error`, `skinF032_error`, `stripC_eq_apply`; lightusd-assets `skin/scripts/check_lean_compiled.py` | proved; replay 1,024/1,024 rows bit-identical with the Lean evaluators, measured 1.2e-6, 1.0e-7, 7.6e-8, 2.1e-8 |
| The whole compiled `lbs_skin_profile` (regression, clamped coefficients, anchoring) is within 8.5e-4 of the exact profile for `τ ∈ [0, 1000]`, `v ∈ [0, 1]`, `ρ ≥ 2⁻⁶⁰`; the anchoring is 13-Lipschitz in its coefficients | `profile32_error`, `dermD32_error`, `h32_error`, `t32_error`, `knot32_error`, `coef32_error`, `anchored_lipschitz`; `check_lean_compiled.py` | proved; replay 256/256 profile rows bit-identical, measured 6.7e-7 |
| Tighter: the compiled strip pass and coat factor are within 2.7e-6 and 3.6e-6 of the exact models (about 100× and 80× tighter); the guard pass is within 39 u on `μ ≤ 11/128`; the whole profile is within 5.7e-4 with per-interval knot spans | `stripPass32_error_tight`, `coat32_error_tight`, `prev32_error_tight`, `bRaw32_rm`, `aRaw32_tight`, `profile32_error_tight`, `knotQ_span`; `check_lean_compiled.py` | proved; replay checks the tight bounds |
| The CMake `mtlxrender` build compiles `pathtrace_spec.c` without contraction, like the `-std=c11` Makefile, so the compiled bounds apply to both host builds (before, GNU mode with `-mfma` fused 31% of dump rows, within the bounds) | LightRT `examples/mtlxrender/CMakeLists.txt`; skin_compiled_dump built both ways | fixed; no fused instructions in the object |
| The binary32 Schlick endpoints are within about 1.3e-4 of the exact ones on all of `α, μ ∈ [0, 1]` | `aRaw32_error_unit`, `bRaw32_error_unit` | proved |
| The GLSL skin closed form is within 95 u of the exact albedo under Vulkan precision (division within 2.5 ULP) | `skin_float_error_vk` | proved |
| The GLSL `tau` and `v` are within 4.7e-6 and 3.4e-5 relative, and the GLSL skin albedo within 2e-4 of the exact model | `tau_rel_vk`, `v_rel_vk`, `skin_pipeline_error_vk` | proved from the GLSL factor bounds, which `skin_glsl_exhaustive_vk` checks on the device at every float input (RTX 3070: 3.41e-6; packaging 2.8e-7) |
| Exit radius and radial CDF on 640 held-out cases | `validate_response.py`, `render_diffusion.py` | median radius error 3.65%, CDF MAE 0.0183, flat level within 0.2%; `--sss-walk` relocates direct NEE and elastic BSDF-sampled light, fluorescence branch stays at hit |
| Optical angular normalization and energy bounds | `profile_mean`, `budget`, `integrated_budget`, `layeredReturn_le_one`, `rounded_cap_budget` | proved with component budgets and supplied rounding bounds |
| Reciprocal spectral reflection | `reflection_swap`, `tests/skin_direction.c`, `lightbsdf_spectral_test` | proved for reciprocal component lobes. Mixed reflection scaled swap error below 1.18e-5. III at 550 nm and roughness 0.4 gives 0.987832 at 70° both ways |
| Skin transmission covers the GGX highlight budget | `grazingPass_budget`, `grazingPass_floor`, `strip_apply_budget` | exact under EXT-003 cell certificates. Extended by `strip_budget` with 63 original Rocq certificates down to cosine 1/16384 and `strip_apply_budget` with 28 low-roughness extension boxes covering μ ∈ [1/32, 11/128] for α < 5/64 (91 certificates total) |
| Incident cosines below the certificate floor 1/16384 are conservative and negligible | lightusd-assets `skin/scripts/validate_response.py`, `skin/reports/validate_response.md` | measured: the pass is zero in the 0.0035° band below the horizon (cosine-weighted hemisphere measure 3.73e-9), keeping the budget without a new certificate; continuing the strip hypothetically changes anchored directional reflectance by at most 2.32e-9 absolute (4.36e-9 relative) across 7,040 held-out cases, versus 0.03354 MC RMS |
| The skin return at normal incidence is the NIST-calibrated C ρ (normal anchoring) and keeps the layer budget | `anchored_one`, `anchored_budget`; LightRT `lightbsdf_skin_test` | exact in Lean; measured normal RMS against the volume MC 0.04178 → 0.02546 (test), 0.04631 → 0.02883 (fresh sweep) |
| A coat over skin keeps the layer budget on the grazing strip (coat's own α and F₀) | `coat_strip_budget` | exact under `StripCertificates` (the same 91 Rocq certificates; includes the smooth-coat extension above 1/32) |
| A full coat passes the skin at grazing; coat factor against a coated reference | LightRT `lightbsdf_skin_test`; lightusd-assets `skin/reports/coat_reference.md` | measured (100,000 photons/case): skin return no longer zero for μ ≤ 1/64; coat-factor RMS against the physical coated MC 1.09 → 0.652 for μ ≤ 1/64 (bare-weighted 0.577), 0.97 → 0.642 on the strip (bare-weighted 0.558), unchanged above the strip (0.310); smooth-coat extension removes the μ = 1/32 dip; rough coats raising grazing return above 1 are not representable |
| The skin interface under a coat uses the coat-relative Fresnel F₀ and keeps the strip budget | `skinF0`, `skinF0_mem`, `skinF0_budget`; LightRT `lbs_skin_f0`, `lbs_skin_pass` | proved for any positive indices and clamped weights (including the smooth-coat extension); measured normal coat factor follows the coat IOR (0.966 / 0.870 vs MC 0.982 / 0.837 at 1.5 / 2.0) |
| The normal return above C ρ in the volume MC is not a second calibration | lightusd-assets `skin/reports/normal_discrepancy.md` | measured: packaged smooth Rn/Rl 1.036 matches C = 1.035; excess is the closed-form fit residual (Rl/ρ 1.02–1.03) plus a roughness rise (+0.2% / +1.3% / +3.1% at 0.2 / 0.4 / 0.7); dermis IOR 1.40 lowers about 1%; v3 and C stay fixed |
| Angular fit against held-out 3D volume transport | `reports/validate_response.md` | integrated RMS 0.11562 → 0.04662; anchored 0.03354 (test) and 0.03708 (fresh), normal RMS 0.04178 → 0.02546 (test) and 0.04631 → 0.02883 (fresh); shape error 0.01977 → 0.02080. Fresh 89.99° RMS 0.25841 → 0.04606 anchored |
| Anchored angular refit on the training archive | `skin/scripts/fit_response.py`, `reports/validate_response.md` | measured: profile clip, caps and quadrature in the anchoring loop; held-out shape 0.02083 → 0.02080 (test) and 0.02143 → 0.02137 (fresh); absolute 0.03352 → 0.03354 (test) and 0.03708 → 0.03708 (fresh); normal gain remains NIST-derived 1.083004 |
| Melanin and epidermis thickness enter only as the melanin column plus the baseline | `tauOf_same_column`, `albedo_same_column_no_base`; `identifiability.md` | proved; measured albedo change along the column at most 0.0086 |
| `skin.h` computes the Lean closed form; the shipped tables satisfy the monotonicity hypotheses | `check_lean_skin.py`, `check_hypotheses.py` | measured: max 2.37e-7 (closed form), 2.44e-7 (pipeline vs double); ratios 143 and 8.7 |
| GLSL and CUDA copies of the skin albedo agree with the C code | `lightbsdf_spectral_vk_test`, `lightbsdf_spectral_kernel_test.cu` | measured: 2.2e-4 and 1.4e-6 relative |
| `mtlxrender --spectral` renders the skin albedo | `render_presets.py` | measured: within 0.0043 linear sRGB of the CIE integral (including the reciprocal transmission cap) |
| An RGB skin albedo can be turned into skin parameters and a spectrum | `skin_from_rgb.py`, `validate_rgb.md` | measured on NIST: mean dE00 0.19-1.25 under D50/A/F2/F11 (generic uplift 1.26-3.54); only melanin x thickness, blood identified |
| The optics of arXiv:2201.10695 as formalized; the uncalibrated layer identities assume common spectra without bilirubin and beta-carotene; its Eq. 1 and Table 2 disagree on 2.303; its g(780) is 0.8462, not 0.84 | `MtlxSpec.SkinAliaga2022` (`tauOf_eq_paper`, `muD_eq_paper`, `eq1_table2_disagree`, `gAniso_780_ne_text`) | proved |

## Not claimed

Accuracy of the RGB lift for saturated colours, the product of two spectra (re-encoding error up
to 2.5 dE00 on the ColorChecker pairs), fluorescent metals, and any bound for the Vulkan and HIP
shaders. Fluorescence is formalized on a finite set of wavelength cells, the discretisation the
renderer uses, not on the continuum.

## Remaining work

The compiled skin bounds cover the strict (unfused) host build only. Next steps, most useful
first: bounds for the GLSL and CUDA copies under GPU rounding (today whole-kernel replay only,
CUDA's default `--fmad=true` not yet replayed); a per-operation `x (1 + δ)` model that also covers
fused builds; an end-to-end coat bound composed with the albedo bound, and float versions of the
energy budgets; committing the generators of the numeric chains, needed before a coefficient
refit; and tighter anchoring and profile bounds (low value). Validation still to run: the replay
after any kernel change, `validate_response.py` after the coefficient refresh and the
`-ffp-contract=off` change, and the Vulkan tests on other drivers. Details:
[remaining work on the compiled bounds](../../doc/design/lightbsdf-spectral.md#skin-subsurface).

## Open points of the skin reference (Aliaga, Hery, Xia, arXiv:2201.10695)

The skin model is compared with this paper and its optics are formalized in `MtlxSpec.SkinAliaga2022`.
Points the paper leaves open or states inconsistently, and the reading used here:

| Point | Evidence | Reading used |
|---|---|---|
| Eq. 1 omits the factor 2.303 (ln 10) that Table 2 applies to haemoglobin; Table 2 prints it as "ln(0)" | `eq1_table2_disagree` | haemoglobin with 2.303 (Table 2); bilirubin and beta-carotene with ln(10), or Eq. 1 as printed in legacy mode |
| g(lambda) as stated gives 0.8462 at 780 nm, the text says 0.84 | `gAniso_780_ne_text` | the formula |
| Table 1 lists a 2100 um dermis, the text models it semi-infinite | text vs table | semi-infinite |
| The exit rule at the surface (Fresnel or not) is not stated | not stated | Fresnel 1.4 to 1 (both variants simulated, `lightusd-assets/skin/reports/validate_paper.md`) |
| No reflectance tables are published | not published | the model is re-simulated, not compared to the paper's numbers |

See the [equation and implementation audit](../../doc/design/lightbsdf-spectral.md#aliaga-skin-audit).
The corrected reference assumes decadic minor pigment extinction. The raw headers
leave this implicit. Historical archives duplicate the internal diffuse estimate in
both incidence columns and store zero radius. New flatland sweeps expose only
`diffuse` and support the paper's 10 nm, million-packet resolution.

The scoped Lean audit covers 6753 theorems in 267 modules; the full extension audit covers 13693 theorems in 600 modules, standard axioms only. `scaledAbs_volume`,
`epi_minor_delta` and `derm_minor_delta` give the exact change for a supplied rational
conversion factor. `derm_v3_delta` includes packaging as an input. The comparison
checks 144 values across both conventions (maximum relative difference 4.4e-16).
The proofs do not establish the empirical extinction convention or the MC estimator.
