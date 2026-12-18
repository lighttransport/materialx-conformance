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
| The knot encoder meets its error budget; importance sampling lowers variance | design doc, `spectrum_var_test`, `spectral_render_test` | measured, not proved |
| The skin albedo (melanin, blood, oxygenation, epidermis) is in [0,1] and keeps the energy bound | `albedo_mem01`, `skin_energy` | proved |
| The skin albedo is non-increasing in blood and melanin (stated hypotheses) | `albedo_antitone_blood`, `albedo_antitone_melanin` | proved |
| Skin albedo limits (no epidermal absorption, non-absorbing and fully absorbing dermis, dark epidermis) | `albedo_tau_zero`, `albedo_u_zero`, `albedo_u_one`, `albedo_opaque` | proved |
| The closed-form skin model reproduces a two-layer Monte Carlo (held-out RMS 0.022, max 0.14) | design doc, `lightusd-assets/skin`, `lightbsdf_skin_test` | measured, not proved |
| The calibrated skin model matches measured skin (NIST forearm set, 50 held-out subjects) | design doc, `calibrate_nist.py` | measured: median RMS 0.025, max 0.032; structured error at 420 nm (version 1 failed: 0.055) |
| The optics of arXiv:2201.10695 as formalized; our skin layers are its compositions without bilirubin and beta-carotene; its Eq. 1 and Table 2 disagree on 2.303; its g(780) is 0.8462, not 0.84 | `MtlxSpec.SkinAliaga2022` (`tauOf_eq_paper`, `muD_eq_paper`, `eq1_table2_disagree`, `gAniso_780_ne_text`) | proved |

## Not claimed

Accuracy of the RGB lift for saturated colours, the product of two spectra (re-encoding error up
to 2.5 dE00 on the ColorChecker pairs), fluorescent metals, and any bound for the Vulkan and HIP
shaders. Fluorescence is formalized on a finite set of wavelength cells, the discretisation the
renderer uses, not on the continuum.
