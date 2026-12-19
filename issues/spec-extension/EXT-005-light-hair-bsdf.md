# EXT-005 — LightHairBSDF (`light_hair_bsdf`)

Status: local draft, unsent. Definition: `materialx/lighttransport/1.0/light_hair_bsdf.mtlx`.
Normative semantics: `doc/design/light-hair-bsdf.md`. Lean: `HairSpec.LightHair`
(`verif/lean/HairSpec/LightHair.lean`, registry `verif/lean/HAIR_EXTENSIONS.md`). Reference
implementation: LightRT `common/light_hair_spectral.hh`. Model data: lightusd-assets `hair/`.

## Request

A hair fiber BSDF with biological inputs (eumelanin, pheomelanin, dye, medulla, cortex air voids) that is
evaluated per wavelength. It extends `chiang_hair_bsdf` (which it equals with no medulla, voids or dye)
with the medulla's extinction and a lobe for the light the medulla and voids scatter.

## Claims and their status

| Claim | Where | Status |
|---|---|---|
| The five lobes never exceed the incident energy, for any escape probabilities in [0, 1] | `light_hair_energy` | proved |
| A pass through cortex, medulla and cortex scatters and transmits at most what enters it | `pass_budget`, `seg_budget` | proved |
| The fitted escape factors lie in [0, 1] | `pade_mem`, `rhoMedulla_mem` | proved |
| Absorption grows with each pigment | `sigmaA_mono_eu`, `sigmaA_mono_ph`, `sigmaA_nonneg` | proved |
| No scatterers: no scattered lobe, Chiang at the absorption-only transmittance; opaque without scattering: only R | `no_scatterers`, `opaque_no_scatter` | proved |
| Without medulla, voids and dye the C++ model equals `chiangEval` with absorption sigma_a(nm) | `light_hair_spectral_test` | measured: 1.0e-15 relative over 2000 random cases |
| The fiber MC reproduces Chiang's lobes without scatterers | lightusd-assets `hair/reports/mc_vs_chiang.md` | measured: within 6e-4 |
| The unscattered lobes with a medulla match the MC (exact chord extinction, no fit) | `hair/reports/fit.md` | measured: max 0.003 |
| The scattered lobe's energy matches the MC | `hair/reports/fit.md` | measured: RMS 0.017 (held-out 0.015), max 0.09 |
| Directional albedo <= 1 per wavelength and sampling matches evaluation | `light_hair_spectral_test` | measured: largest 0.976; E[f/pdf] within tolerance |
| The pigment spectra reproduce d'Eon et al.'s RGB absorption | design doc | measured: within 3% at 650 / 450 nm |
| Measured hair colours | lightusd-assets `hair/reports/validate_cave.md` | measured: light CAVE swatches within dE00 1.3-3.5 (D65/A/F11); dark swatches limited by the swatch model; pigment split not identifiable |
| Chiang's cuticle shifts | `hair/reports/cuticle_tilt.md` | measured: signs and order hold; sizes R 0.6x, TT 1.3-2.1x, TRT 1.1-1.3x |
| `facet_shifts` reproduces the tilted-facet shifts | `hair/reports/cuticle_tilt.md` | measured: largest ratio residual R 0.034, TT 0.094, TRT 0.066 |
| Round-fiber energies hold for eccentric hair | `hair/reports/ellipse.md` | fails beyond small eccentricity: TT moves by 0.04 / 0.10 / 0.18 at aspect 0.9 / 0.8 / 0.7 |
| `aspect` (raised internal Fresnel) matches eccentric fibers | `hair/reports/fit_ellipse.md` | measured: TT RMS 0.093 -> 0.014, TRT 0.055 -> 0.023, TRRT+ 0.029 -> 0.014 (aspect 0.6-1) |
| Any internal Fresnel in [0, 1] keeps the energy bound; f2 = f is Chiang | `light_hair_energy_ellipse`, `ellipseLobes_round` | proved |
| The render-swatch gap came from the Kubelka-Munk constants | `hair/reports/validate_cave.md` (model 2), `render_tress_tubes.md` | measured: rendered-curve swatch model RMS 0.0095 with one constant; tubes and ribbons equal |
| Multiple scattering conserves energy in a path tracer | `hair/reports/render_tress.md` (mtlxrender --spectral) | measured: furnace 0.997 |
| Hair-to-hair multiple scattering in LightRT `common/` conserves energy | LightRT `hair_test --env-const 0.5 --hair-bounces 64` | measured: furnace 1.004 +- 0.004 (pigment-free), 0.991 (medulla 0.3) |
| GLSL port equals the C reference | LightRT `light_hair_vk_test` | measured: 6.0e-4 relative (RTX 3070), bound 1e-3 |
| CUDA port equals the host | LightRT `examples/mtlxrender/tests/light_hair_kernel_test.cu` | measured: pdf 7e-14, directions 2e-15 |
