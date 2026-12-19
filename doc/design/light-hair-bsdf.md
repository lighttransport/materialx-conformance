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

## Validation against measured hair (CAVE)

The pigments are fitted to the six swatches of the CAVE multispectral hair image (lightusd-assets
`hair/reports/validate_cave.md`; data fetched at run time, "available to the research community", no other
licence). Each band is calibrated through the ColorChecker neutral row; the white patch is clipped and
not used. Range 420-700 nm. A swatch is treated as a Kubelka-Munk medium of fibers whose albedo is the
model's h-averaged lobe energy, with three global constants (coverage, absorption-to-backscatter ratio,
weight of the surface reflection).

- The light swatches (blond, auburn, red-brown) agree within CIEDE2000 1.3-3.5 under D65, A and F11.
- Under A and F11 the spectral model is closer to the measurement than a D65-RGB pipeline for 5 of 6
  swatches.
- The dark swatches are limited by the swatch model's floor (0.033 against a measured 0.018 at 450 nm).
- A second swatch model replaces Kubelka-Munk with the rendered tress curve R(sigma) of mtlxrender
  (`hair/model/tress_curve.json`) times one scale: median RMS 0.0095 against Kubelka-Munk's 0.0086, with
  one free constant instead of three. The earlier gap between renders and the Kubelka-Munk model (red and
  blond 0.16 rendered against 0.52 predicted) came from Kubelka-Munk's free constants, not from the
  render geometry: ribbon and tube tresses give the same 0.159.
- Eumelanin and pheomelanin cannot be separated from 420-700 nm reflectance; only the total absorption is
  determined.

## Fiber geometry checks (fiber Monte Carlo)

- **Cuticle tilt** (`hair/reports/cuticle_tilt.md`). With tilted facets the lobe shifts have Chiang's
  signs and order, but averaged over h their sizes are R 0.6x, TT 1.3-2.1x and TRT 1.1-1.3x of
  2 alpha, alpha and 4 alpha.
  - Input `facet_shifts` (default off, which keeps Chiang's shifts) scales them by fitted factors:
    k_R = 0.585, k_TT = 1.283 + 1.600 (1/cos theta_o - 1), k_TRT = 1.050 + 0.613 (1/cos theta_o - 1).
    Largest residual of the ratio: R 0.034, TT 0.094, TRT 0.066.
  - The shifts only move lobes; energies, the bound and the sampler's weights are unchanged.
- **Elliptical fibers** (`hair/reports/ellipse.md`, `fit_ellipse.md`). At aspect 0.9 / 0.8 / 0.7, TT energy
  moves by up to 0.04 / 0.10 / 0.18 into TRT and TRRT+ (orientation uniform).
  - Input `aspect` b (default 1, round, at equal cross-section area) raises the internal Fresnel:
    f2 = min(1, f + 0.502 (1 - b)^1.133 (1 + 2.515 sin^2 theta_o) (1 - f)). The lobes become
    R = f, TT = (1 - f)(1 - f2) t, TRT = (1 - f) f2 (1 - f2) t^2, TRRT+ = (1 - f) f2^2 (1 - f2) t^3 / (1 - f2 t).
  - Against the fiber Monte Carlo at aspect 0.6-1 and inclination 0-60 degrees: TT error RMS 0.093 -> 0.014
    (max 0.39 -> 0.064), TRT 0.055 -> 0.023, TRRT+ 0.029 -> 0.014. R is unchanged.
  - Lean `HairSpec.LightHair.light_hair_energy_ellipse`: the five lobes stay within the incident energy
    for any f2 in [0, 1]; `ellipseLobes_round`: f2 = f gives Chiang's attenuation.
  - It is an average over orientation: a fiber seen along its long or short axis is not modelled.

## Renderers

- LightRT `common/` (RGB): `light_hair::evalRGB`. Direct light by default; with
  `RenderSettings::hair_bounces` (hair_test `--hair-bounces N`) a hair BSDF sample blocked by another fiber
  continues through it with the same BSDF, environment sampling and MIS. Furnace (`--env-const`, 4000
  pigment-free strands, 64 bounces, 512 spp): 1.004 +- 0.004 of the environment; with medulla 0.3, 0.991.
- mtlxrender `--spectral` (path tracing, multiple scattering): the C port
  `examples/mtlxrender/light_hair.h`, on ribbon geometry (fiber direction dP/du, offset h = 2v - 1) or,
  with `--hair-tubes r`, on tube meshes (h from the radial shading normal; shadow and bounce rays start
  past the fiber's own chord).
  - It equals the C++ reference to 6e-8 relative in float.
  - Furnace: a pigment-free tress returns 0.997 of the dome's radiance with 64 bounces.
  - Tube tresses under D65, A and F11 (`hair/reports/render_tress_tubes.md`) keep the presets' order and
    hue. Their furnace is 0.929 at 64 bounces, which is truncation: 512 bounces give 0.990.
- GLSL `vk/shaders/light_hair.glsl`: within 6.0e-4 of the C reference on an RTX 3070 (65,407 random cases;
  test bound 1e-3).
- CUDA (`light_hair.h` with `LH_FN`): equal to the host.

## Limits

- **Measured data is sparse.** Six CAVE swatches in one camera image with non-uniform lighting. No public
  measured hair BCSDF set was found. The pigment spectra rest on d'Eon et al.'s three-channel values,
  checked against those swatches.
- **Fiber geometry.** Eccentricity and cuticle tilt are fitted corrections (above), not exact optics; the
  ellipse correction averages over orientation, and the tilt factors leave residuals up to 0.09 of the ratio.
- **Scattered-lobe shape.** Only its energy is fitted per case. Its shape (uniform longitudinal, a single
  azimuthal `k`) is fitted globally, and it is not reciprocal.
- **Renderer coverage.** LightRT's `common/` renderer has hair-to-hair multiple scattering only under the
  environment map; point, sphere and rect lights still reach hair directly only, and paths stop at
  non-hair surfaces. mtlxrender path-traces everything, on ribbon or tube meshes (no analytic curve
  primitive).
