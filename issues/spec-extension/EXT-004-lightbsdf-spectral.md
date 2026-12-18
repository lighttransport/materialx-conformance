# EXT-004 — spectral LightBSDF (`lightbsdf_spectral_surface`)

Status: local draft, unsent. Definitions: `materialx/lighttransport/1.0/lightbsdf_spectral.mtlx`.
Normative semantics: `doc/design/lightbsdf-spectral.md`. Lean: `MtlxSpec.LightBsdfSpectral`
(`verif/lean/MtlxSpec/Extension/LightBsdfSpectral.lean`). Reference implementation: LightRT
`examples/mtlxrender/lightbsdf_spectral.h`.

## Request

A spectral variant of EXT-003 for MaterialX renderers: a `spectrum8` type (eight cosine-basis
coefficients over 380-780 nm), colour inputs of that type, a Sellmeier index for the specular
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

## Not claimed

Accuracy of the RGB lift for saturated colours, the product of two spectra (re-encoding error up
to 2.5 dE00 on the ColorChecker pairs), fluorescent metals, and any bound for the Vulkan and HIP
shaders. Fluorescence is formalized on a finite set of wavelength cells, the discretisation the
renderer uses, not on the continuum.
