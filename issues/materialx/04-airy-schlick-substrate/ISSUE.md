# Thin-film Airy Fresnel halves Schlick-substrate reflectance

Status: open (upstream reference-implementation finding), 2026-11-19, MaterialX `9176de82`
(`pbrlib/genglsl/lib/mx_microfacet_specular.glsl`, `mx_fresnel_airy`,
`FRESNEL_MODEL_SCHLICK` branch). Not sent upstream.

For a generalized-Schlick substrate (OpenPBR metals and Standard Surface metals),
`mx_fresnel_airy` sets each polarization's film-substrate reflectance to half the
unpolarized Schlick value:

    R23p = 0.5 * f;
    R23s = 0.5 * f;

At the end, the two polarizations are averaged again:

    // Average parallel and perpendicular polarization
    I *= 0.5;

The substrate reflectance is therefore halved twice. The unpolarized `f` is already the
mean of the polarizations, so using `R23p = R23s = f` keeps the average equal to `f`.

## Discriminator

Take a film whose IOR equals the outside medium (`thin_film_ior = 1`, so `eta2 = 1`). That
film is optically absent: `R12 = 0`, `T121 = 1`, `r123 = 0`, and only the DC term remains.
The expected reflectance is `f`. The reference returns `0.5 f` (`python3 repro.py`):

    substrate f = 1.00: airy (film ior 1) = 0.5000  expected 1.0000

## Evidence

- LightRT's CPU BSDF ports the function verbatim (`schlick_airy`). A white-furnace render of
  a white OpenPBR metal sphere (`base_color` 1, `base_metalness` 1, roughness 0.2,
  `thin_film_weight` 1) under a uniform white environment returns a mean of about **0.50**
  for every thickness > 0, and **0.998** without the film (`tests/gpu-furnace/`, CPU column).
- Gold-like `base_color` (0.9, 0.6, 0.3): no film gives 0.598. A film with
  `thin_film_ior = 1`, which should be identical to no film, gives 0.361.
- The conductor branch (`mx_fresnel_conductor_polarized`, which uses true per-polarization
  values) and the dielectric branch do not halve.
- The LightUSD GPU path tracers (Vulkan RT and HIP) do not halve. They return 0.997 for the
  white filmed metal.

## Suggested fix

In the Schlick branch, use `R23p = f; R23s = f;`, or derive polarized values from
`mx_f0_to_ior(F0)` the way the dielectric branch does. Either keeps the
`thin_film_ior = 1` limit equal to the film-free Fresnel.
