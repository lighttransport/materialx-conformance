# MaterialX thin-film controls do not affect OSL testrender

Status: open reference-renderer limitation, observed with OpenShadingLanguage
`9daade09ea55c08aa0e0437f03a275dc3af52219` and MaterialX `9176de82`.

In a uniform white environment, `scripts/osl_image_compare.py` with
`--probe-pearl-film --exr-reader ...` renders a pearl material with film weight
0 and 1, both with and without subsurface. The two OSL EXRs are identical in
each pair (maximum absolute linear difference 0). The corresponding LightRT
images differ by up to 0.316197. With matching tent pixel filters, the
white-environment fitted linear RMSE for the no-subsurface pearl rises from
0.015741 without film to 0.042086 with film, at 256 samples/pixel.

MaterialX's generated OSL passes `thinfilm_thickness` and `thinfilm_ior` to the
dielectric closure. In this OSL revision, the BSDL MaterialX dielectric
closure declares those inputs, but its implementation does not reference them.
The observation does not establish that all OSL implementations ignore film,
or that LightRT's film response is correct. MaterialXView comparisons provide
separate evidence for selected positive-film cases.

See [OSL validation](../../doc/validation/osl-validation.md) for setup and
comparison limitations.

Reproduced on 2026-11-15 with a fresh isolated build of the same pinned OSL and
MaterialX revisions. Both subsurface settings again have exactly identical OSL
film-on/off float EXRs under white and HDR illumination. LightRT toggle maxima
are 0.318293 (white) and 3.796642 (HDR). Generated shaders still pass the film
parameters; the BSDL dielectric implementation still does not read them. No OSL
patch was made. See [fresh comparison evidence](../../doc/validation/osl-pinned-baseline.md).

## Patched 2026-11-16

`patches/osl/0003` ports `mx_fresnel_airy` (dielectric model) into BSDL's `DielectricFresnel`.
It applies on front-side RGB shading; transmission uses `1 - F`. The port agrees with LightRT's
independent `fresnel_airy` to 2e-7 over 66 (angle, thickness, film IOR) points. With the
patch, the white-environment pearl gate is at exposure 0.9937 and RMSE 0.0128 (previously
0.7988 and 0.0262). The pearl film-on case is at 0.0128 and 0.0235 linear (previously 0.0421
linear), and film on/off OSL renders now differ. Still open: backside and spectral film,
which keep the plain Fresnel.
