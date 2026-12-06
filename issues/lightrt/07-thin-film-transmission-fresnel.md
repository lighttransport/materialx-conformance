# Thin film changes OpenPBR glass reflection but not transmission

Status: fixed locally 2026-11-16 (`film_transmission_ratio` in `bsdf.c`, LightRT and LightUSD);
found while auditing the certified dielectric compensation.
Affects LightRT `examples/mtlxrender/bsdf.c` and the vendored LightUSD copy
(`src/external/lightrt/mtlxrender/bsdf.c`). Not sent upstream.

With `thin_film_weight > 0` on an OpenPBR base, the dielectric reflection lobe uses
`lerp(F_dielectric, F_airy, thin_film_weight)`. The rough transmission lobe
(`eval_rough_transmission`) and the glass sampler still weight transmission by
`1 - fresnel_dielectric(cos, eta)`, which is the plain Fresnel. The interface therefore
satisfies `R + T = 1` only where the film leaves the reflectance unchanged. Where the film
raises the reflectance, it creates energy, and where it lowers it, energy is lost.

Example (IOR 1.5, film 400 nm, film IOR 1.3, incidence cosine 0.3): the film reflectance
is (0.2075, 0.1505, 0.1228) RGB against about 0.10 for plain glass at that angle. The sum of
the film's reflection and the plain transmission is about 1.1 in the red channel. The
values come from `fresnel_airy` and agree with an independent port of MaterialX
`mx_fresnel_airy` to 2e-7 (OSL patch `patches/osl/0003`).

MaterialX `mx_dielectric_bsdf` evaluates reflection and transmission with the same
`FresnelData`, so the transmission there sees the film too. The fix is to compute the
transmission weight as `1 - F` from the same blended film Fresnel as the reflection,
evaluated per channel at the transmission half-vector cosine. This makes the transmission
tint view- and wavelength-dependent. The certified `--energy-mode conservative` route
excludes films (`thin_film_weight == 0` is part of its domain), so it is unaffected.

## Fix (2026-11-16)

`eval_rough_transmission` and the glass sampler multiply the transmission weight by the
per-channel factor `(1 - F_film) / (1 - F_plain)`. Here `F_film = lerp(F_plain,
fresnel_airy(cos, 1/eta, ...), thin_film_weight)` is the same Fresnel that the base
reflection lobe uses on that side. The new test `film_energy` (LightRT ctest and LightUSD
`tool-lusdrender-mtlx-film-energy`) integrates R + T per channel over the full sphere: rough
glass at roughness 0.5, a film of IOR 1.3 at 250, 400 and 600 nm, entering and exiting, 4 views.
Maximum per-channel albedo is **0.99579** with the fix, and **1.07841** when the old behaviour is
compiled back in with `-DBSDF_TEST_PRE_FILM_FIX`, so the old code created up to 7.8% energy.
LightRT ctest 13/13; goldens 26/26 unchanged, since no golden uses a film on transmission.
