# LightHairBSDF: biophysical, spectral hair fiber BSDF (EXT-005)

MaterialX node `light_hair_bsdf` (`materialx/lighttransport/1.0/light_hair_bsdf.mtlx`). Status: draft.
C++ reference: LightRT `common/light_hair_spectral.hh`. Lean: `HairSpec.LightHair`. Model data, Monte Carlo
and fits: lightusd-assets `hair/`. It is the hair counterpart of the skin model in EXT-004
(`lightbsdf-spectral.md`, "Skin").

## Model

Lengths are in fiber radii, as `chiang_hair_bsdf`'s absorption. At wavelength `nm`:

- **Pigments.** `sigma_a = c_eu E(nm) + c_ph P(nm) + dye(nm)` with `E = 0.697 (nm/550)^-3.33` and
  `P = 0.400 (nm/550)^-4.70`. The amplitudes are d'Eon et al. 2011's per-unit absorption at 550 nm. The
  exponents reproduce their red and blue values: E gives 0.40 / 1.36 at 650 / 450 nm against 0.419 / 1.37,
  and P gives 0.182 / 1.03 against 0.187 / 1.05. The eumelanin exponent is the skin model's.
- **Passes.** At the hit offset `h`, `gamma_t` and `theta_t` are Chiang's. Every internal pass of a circular
  fiber has the same chord, of projected length `2 cos gamma_t` and distance `sin gamma_t` from the axis.
  Its medulla part is therefore exactly `2 sqrt(m^2 - sin^2 gamma_t)`; all lengths are divided by
  `cos theta_t`. The chord crosses cortex `Lc/2`, medulla `Lm` and cortex `Lc/2`. Each segment transmits
  `e^(-mu_t l)` and scatters `mu_s / mu_t (1 - e^(-mu_t l))` of what reaches it. The cortex has `sigma_a`
  plus the void scattering; the medulla has `medulla_melanin * sigma_a` plus `medulla_scatter`.
  The pass transmits `t` and scatters `sigma_m` (in the medulla) and `sigma_c` (in the cortex).
- **R, TT, TRT, TRRT+.** `chiang_hair_bsdf`'s M_p and N_p with Chiang's attenuations at `t`.
- **S (scattered).** `A_S = rho_m Im + rho_c Ic`, where `Im, Ic = (1 - f) sigma_{m,c} / (1 - f t)` is the
  light first scattered there, summed over passes. The escape probabilities are fitted to the Monte Carlo:
  - `rho_m = Pade(a1 sigma_a (1 - m) + a2 sigma_a) (1 - v_m) / (1 + a3 v_m)` and
    `rho_c = Pade(b1 sigma_a / sqrt(sigma_a + b2 voids (1 - g)))`;
  - `Pade(x) = 1 / (1 + x + x^2/2 + x^3/6)` and `v_m = sqrt(sa_m / (sa_m + mu_s,m (1 - g)))`;
  - `a1 0.808, a2 0.727, a3 0, b1 1.948, b2 0.0464`.

  Its shape is `M_S = 1/2` (uniform over the sphere: the MC's mean square deviation from the specular
  cone, 0.66, is the sphere's) and `N_S = (1 + 0.349 cos phi) / (2 pi)`, which favours the light's side.
- **Energy.** Per pass `sigma_m + sigma_c + t <= 1`, so the five lobes carry at most the incident energy
  (`light_hair_energy`, `pass_budget`).
- **Reduction.** With no medulla, voids or dye the model is `chiang_hair_bsdf` with absorption `sigma_a(nm)`.
  `light_hair_spectral_test` checks this against `hair_chiang::chiangEval` to 1e-15.

## Monte Carlo and fit

`hair/mc/fiber_mc.c` traces photons through an infinite circular cylinder: index 1.55 with unpolarised
Fresnel, a concentric medulla, cortex voids, Henyey-Greenstein scattering, and incidence offsets uniform
in `h`. It counts the energy leaving by lobe order and the scattered light's angular histogram.

- **Without scatterers** it matches Chiang's lobes averaged over `h` within 6e-4 (`mc_vs_chiang.md`;
  absorption 0-2, inclination 0-60 degrees).
- **The fit sweep** covers 768 cases: cortex absorption 0-3, medulla 0-0.5 of the radius with scattering
  0-100, voids 0-10 in half the cases, `g` 0-0.8, inclination 0-70 degrees.
- **Unscattered lobes** (no fitted parameter) are within 0.003 of the MC.
- **The scattered lobe's energy** has RMS error 0.017 and max 0.09. Fitted on three quarters of the cases,
  its held-out RMS is 0.015.

The first attempt used the difference of the lobes with and without scattering as the intercepted
light. It failed: light scattered early in dense voids avoids absorption it would otherwise suffer, and
leaves more energy than that difference.

## Implementation

`light_hair::evalSpectral` gives the value at the renderer's wavelengths. `evalRGB` integrates 81
wavelengths under D65 to linear sRGB, for LightRT's RGB renderer: it is exact for direct light whose
spectrum is D65's. `sample` and `pdf` pick a lobe by its energy at 450 / 550 / 650 nm and sample it like
`chiangSample`; S draws `sin theta` uniformly and `phi` by Newton on its CDF. `hair_test --light-hair` has
presets: black, brown, auburn, blond, red, grey, dyed. `light_hair_spectral_test` checks:
- the Chiang reduction;
- a per-wavelength furnace (largest directional albedo 0.976);
- sampling against uniform integration;
- the pigment ordering.

## Limits

- **No measured hair spectra.** The candidate (CAVE multispectral skin and hair) has an unreadable page and
  an unresolved licence, and no public measured hair BCSDF set was found. The pigment spectra rest on
  d'Eon et al.'s three-channel values.
- **Fiber geometry.** The fiber is circular and the MC has no cuticle tilt; the model takes the tilt from
  Chiang's shifts. Eccentricity is not modelled.
- **Scattered-lobe shape.** Only its energy is fitted per case. Its shape (uniform longitudinal, a single
  azimuthal `k`) is fitted globally, and it is not reciprocal.
- **Renderer coverage.** LightRT's renderer shades hair with direct light only, so a light tress
  renders darker than with multiple scattering. mtlxrender has no curves yet.
