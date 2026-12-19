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
| Measured hair colours | none | open: no measured hair spectra used (CAVE licence and download unresolved) |
