# Diffuse base ignores total internal reflection inside partially transmissive OpenPBR

Status: fixed locally 2026-11-16 in LightRT `bsdf.c` (`eval_reflection_split`) and to be
vendored into LightUSD; found by a full-sphere energy sweep. Not sent upstream.

Material: OpenPBR, white base (`base_color` 1), `transmission_weight` 0.5, IOR 1.5,
roughness 0.3. When shaded from inside (the outward normal faces away from the view), at a view
cosine of 0.4, which is past the critical angle, the full-sphere power integral through
`bsdf_eval_lobes` (1,024² nodes, converged) was:

| Lobe | Before | After |
| --- | ---: | ---: |
| diffuse | 0.4458 | 0.0000 |
| specular reflection (TIR) | 0.9512 | 0.9512 |
| transmission | 0.0062 | 0.0062 |
| **total** | **1.4031** | **0.9573** |

The diffuse lobe sits under the dielectric specular layer and is attenuated by
`1 - albedo`. That albedo came from MaterialX's F0-based fit, `(a f0 + b) comp`, which is the same
on both sides (F0 is symmetric) and cannot represent TIR. From inside glass, the reflection
lobe reflects nearly everything past the critical angle, while the diffuse kept about 89%.

A first fix, using at least the exact view Fresnel, was not enough below the critical angle:
the albedo was still 1.061 at mu 0.8, because rough interior reflection also reflects totally on
tilted microfacets. Final fix: when inside (reciprocal interface IOR below 1) with `glass_w > 0`,
the albedo is `max(fit, F_view, comp * R_interior)`. `R_interior(mu, alpha, eta)` is the
reflection lobe's directional albedo, sampled by VNDF and tabulated per IOR (the same uncertified
machinery as `--ms-dielectric`). New test `interior_energy` (LightRT; LightUSD
`tool-lusdrender-mtlx-interior-energy`): exiting at roughness 0.3 and 0.7, five views, maximum
**0.99347** (previously 1.403). LightRT ctest 15/15, goldens 26/26, LightUSD MaterialX tests
11/11, and the MaterialXView comparison still passes. Remaining sweep residual: a white opaque
base with a film reaches 1.0074, a small film-attenuation approximation. Rough-0.05 sweep values
are quadrature-limited.

Open question for the spec: what the opaque (`1 - transmission`) fraction of an OpenPBR base
means when seen from inside the transmissive volume is not defined.
