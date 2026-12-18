# LightBSDF spectral (EXT-004)

Spectral variant of LightBSDF (`doc/design/lightbsdf.md`, EXT-003). Same parameter names, lobes
and layering rule; every colour is a spectrum, the index of refraction may depend on
wavelength, and the diffuse lobe may fluoresce. Definitions:
`materialx/lighttransport/1.0/lightbsdf_spectral.mtlx`. Status: draft; the C reference and the
Lean model are steps 4 and 5 of the plan and do not exist yet.

Goals: fewer metamerism errors than RGB for reflectance, illuminant and sensor changes;
dispersion; fluorescence; and no extra cost in the shading hot path beyond one 8-term
evaluation per sampled wavelength.

## Spectrum representation: `spectrum8`

Eight float coefficients `c0..c7` (two float4, `lo` = c0..c3, `hi` = c4..c7) of a cosine series
on the wavelength interval 380-780 nm:

```
t = (lambda - 380) / 400,     s(lambda) = sum_{k=0..7} c_k cos(k pi t)
```

Decoding clamps: reflectance and transmittance to [0, 1], emission shapes to >= 0. Outside the
interval the spectrum is zero. The cosine basis is the even extension of the signal, so there is
no jump at the interval ends (a plain Fourier series would ring there).

Operations:

| Operation | Rule | Exact? |
|---|---|---|
| mix, scale by a scalar, sum | componentwise on coefficients | yes (before the clamp) |
| product of two reflectances | decode on a 401-point (or per-sampled-wavelength) grid, multiply, re-encode | approximate |
| evaluate at lambda | `sum c_k cos(k pi t)` via one `cos` and the Chebyshev recurrence | exact |
| to XYZ | 8 x 3 matrix per illuminant and observer (precomputed) | exact for the series |

### Measured accuracy

`scripts/spectral-basis-sweep.py` fits each basis to the 24 ColorChecker Classic 2018 patches
(401 bands) and reports CIEDE2000 between the XYZ of the measured and the reconstructed
spectrum, for the CIE 1931 2 degree observer, with a perfect reflector as white. D65, 5 nm CIE
tables interpolated to 1 nm.

| Basis (D65) | mean dE00 | max dE00 | worst patch |
|---|---:|---:|---|
| cosine, 4 terms | 6.51 | 12.75 | 8.PB |
| cosine, 6 terms | 1.40 | 4.56 | 15.RD |
| **cosine, 8 terms** | **0.40** | **1.39** | 19.WH |
| cosine, 10 terms | 0.30 | 1.10 | 19.WH |
| cosine, 12 terms | 0.14 | 0.40 | 20.N8 |
| 8 uniform bands, linear | 2.62 | 6.84 | 9.MR |
| 12 uniform bands, linear | 0.79 | 2.10 | 9.MR |

Eight terms, the float4 x 2 packing, meet the target (mean < 1, max < 2); six do not. Eight
uniform bands are about seven times worse than eight cosine terms, so band interpolation is not
used.

The same eight terms under other illuminants (reflectance fit unchanged):

| Illuminant | mean dE00 | max dE00 | product of two patches: mean / p99 / max |
|---|---:|---:|---|
| D65 | 0.40 | 1.39 | 0.51 / 1.89 / 2.49 |
| D50 | 0.40 | 1.44 | 0.50 / 1.78 / 2.49 |
| A | 0.36 | 1.21 | 0.47 / 1.68 / 2.02 |
| F2 | 0.64 | 1.76 | 0.78 / 2.46 / 3.48 |
| F11 | 1.12 | 2.86 | 1.22 / 3.00 / 3.38 |

The product column is (decode a) x (decode b), re-encoded to 8 terms, against the exact
product of the measured spectra over all 576 pairs.

Limits that follow from these numbers:

- Under smooth illuminants (D65, D50, A) eight terms are within target. Under the narrow-band
  F11 they are not (max 2.86), and ten terms barely help (mean 1.03, max 3.17): the error comes
  from spectral features narrower than the basis, not from the term count. An application that
  needs F-series accuracy must evaluate reflectance at sampled wavelengths from the full-band
  data (the spectral EXR) rather than from `spectrum8`.
- A product of two reflectances can reach 2.5 dE00 (3.5 under F2), above the single-spectrum
  figure. Layer tints that multiply many spectra accumulate this; the product is therefore
  taken once per material evaluation, not per bounce.
- The test spectra are smooth measured reflectances. Saturated or fluorescent spectra need
  their own checks, and emission spectra are not claimed to meet this accuracy.

### Differences from the plan

The plan named Meszaros-Peters trigonometric moments (positive by construction). The sweep
adopts the real cosine series with a clamp instead: it is linear for mix, reaches the accuracy
target with eight reals (moments of order 3 give seven), and the bound `0 <= s <= 1` is
enforced by the clamp rather than by the representation. The Lean statement is therefore about
the clamped decode. A bounded-moment variant stays open if a patch set shows clamp artifacts.

## RGB lift

`spectrum8_from_color3` must satisfy: (1) white (1,1,1) maps to a flat 1; (2) the decoded
spectrum of an sRGB colour inside the gamut reproduces that colour under D65 (round trip
dE00 below 1); (3) the map is smooth. The reference implementation encodes the Jakob-Hanika
sigmoid-polynomial spectrum of the colour into eight coefficients, using a baked table; the
table and its round-trip error are step 4 work.

## Spectral textures

`image` with type `spectrum8` reads a spectral OpenEXR (`T.<wavelength>nm` channels, or the
Fourier layout of the vendored tinyexr) and resamples each texel to eight coefficients at load.
Texture filtering acts on the coefficients, which is exact for the linear filters.

## Wavelength-dependent index

`specular_ior` is the index at 550 nm. With `specular_ior_sellmeier_b/c` not all zero,

```
n(lambda)^2 = 1 + sum_{i=1..3} B_i l^2 / (l^2 - C_i),    l = lambda in um, C_i in um^2
n = clamp(sqrt(max(n^2, 0)), 1.05, 3)
```

The clamp keeps the model total: any coefficients give a valid index, as in EXT-003. The same
holds for the coat. A polynomial or Cauchy fit is expressed by the three-term Sellmeier form;
no separate parameter is defined. Fresnel and F0 are evaluated per wavelength with `n(lambda)`.
Refraction through a dispersive dielectric makes the path wavelength-dependent: a renderer
uses hero-wavelength sampling (four wavelengths per sample, stratified in the interval) and
terminates the secondary wavelengths at a refracting dispersive vertex.

## Fluorescence

For the diffuse and subsurface lobes only. Let `a(lambda)` be `fluorescence_excitation` in
[0, 1], `E(lambda)` the emission shape normalised to a unit integral, `Phi` the yield and
`rho(lambda)` the reflectance of the lobe. For incident spectral radiance `L`, the lobe returns

```
out(lambda) = rho(lambda) (1 - a(lambda)) L(lambda) + Phi E(lambda) integral a(l) rho(l) L(l) dl
```

Energy: with `rho <= 1` and `Phi <= 1`, the integral of `out` over wavelength is at most the
integral of `L`. **The per-wavelength albedo bound of EXT-003 does not hold for a fluorescent
material** (emission can exceed the incident radiance at a wavelength); the statement becomes
a bound on total energy. With `Phi = 0` the model is exactly the non-fluorescent one and the
per-wavelength bound holds.

Renderer rule: a fluorescent diffuse vertex changes wavelength, so it ends hero-lane
coherence; the lane is continued by sampling the incident wavelength in proportion to
`a(l) rho(l)`. Fluorescence through glass, or from the coat, is not modelled.

## Energy statement (for the Lean track)

For `fluorescence_yield = 0`: for every wavelength, every parameter value and either side of
the surface, the directional albedo is in [0, 1], reusing `lightBsdf_energy` pointwise
(the bounds `U(alpha, F0, mu)` depend on `F0(lambda)` only through values in [0, 1]).
For a yield in [0, 1]: total energy over the visible interval does not increase. The mix and
clamp laws of `spectrum8` are part of the model.

## Not in this extension

Polarisation, thin film (still removed from EXT-003), wavelengths outside 380-780 nm, and
spectral volume scattering beyond the per-primary radius interpolation.
