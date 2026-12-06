# Rough transmission produces pixels above 1 in a white furnace

Status: fixed locally 2026-11-16 in LightRT `examples/mtlxrender/bsdf.c`
(`interior_glass_rebalance`) and vendored into LightUSD. Not committed upstream.

In the OSL comparison probe (an OpenPBR sphere, `base_weight` 0, IOR 1.6, roughness 0.7,
`transmission_weight` 1, uniform white environment of radiance 1, 128², 256 spp, CPU), the
LightRT EXR has 168 of 49,152 channel values above 1. The maximum is 31.97 and the
99.9th percentile is 1.98. The values above 1 sum to an excess of 254.1, and clamping at 1
lowers the frame mean from 0.1399 to 0.1347. A passive material in a radiance-1 furnace
cannot have a pixel expectation above 1. A 256-sample pixel average of 32 therefore implies
single-sample weights of several thousand: the estimator for this lobe has a heavy tail.
The same render at roughness 0.02 has values only slightly above 1 (mean excess 0.012),
which is consistent with ordinary noise.

Cause: OpenPBR glass reflects through the base specular lobe, and the glass branch is
transmission-only. That lobe is selected with an F0-based probability (`lumS`, about 0.08).
Inside the sphere, past the critical angle, reflection carries nearly all the energy, so each
internal bounce that selects it weighs about 1/0.08. The estimator is unbiased but
heavy-tailed: three internal bounces give a weight of about 1,700.

Confirmed by experiment: raising the specular selection weight removes every pixel above 1
(168 -> 0) and leaves the mean unchanged (0.1399 -> 0.1386).

Fix: when shading from inside OpenPBR glass, the base specular lobe also gets the glass
branch's probability, and all probabilities are renormalised. Sampling and evaluation apply
this identically, so the MIS pdfs stay consistent, and entering rays are unchanged. On the
probe: 0 values above 1, mean 0.1394. LightRT ctest 14/14; the `diffuse_mixture`
expectations now use the side-dependent glass probability `pg/(1+pg)`.

Restricted to rough glass (`alpha > 0.01`) on 2026-11-16 after a regression. Applied to
smooth glass too, the extra interior reflection samples tripled the noise of the
depth-limited MaterialXView comparison (`--pt-max-depth 2`, official OpenPBR glass,
roughness 0). There, RMSE went from 0.0095 to 0.0324 against a 0.02 gate. That was variance,
not bias: at 4,096 spp the values were 0.0053 (old) and 0.0160 (new). With the restriction,
smooth glass uses the old sampling again: the comparison is back to 0.0095, and the original
`open_pbr_glass` golden passes (RMSE 0.0048, no regeneration needed). The rough probe is still
firefly-free (mean 0.1394). LightUSD MaterialX tests 10/10.

Impact on the OSL rough-glass probe: the remaining difference after this fix and
`issues/osl/03` is explained by `issues/materialx/02` (double Fresnel in the OpenPBR graph).
