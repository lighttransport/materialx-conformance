# testrender rough refraction is biased dark, and compensation hides it

Status: open, found 2026-11-16 at OSL `9daade09`. Patch `patches/osl/0004` adds an opt-out
for path regularization. Not sent upstream.

Probe: an OpenPBR sphere (`base_weight` 0, `specular_ior` 1.6, `specular_roughness` 0.7,
`transmission_weight` 1) in a uniform white environment, 128², OSL `-aa 16`, rendered via
`scripts/osl_image_compare.py --probe-transmission-ior`. The table gives the mean linear
radiance over the frame:

| Renderer configuration | Mean |
| --- | ---: |
| OSL default (multiple-scatter compensation on) | 0.2239 |
| OSL `--bsdl-single-scatter` | 0.0822 |
| ... with `use_bvn_refraction = false` (experimental rebuild) | 0.0973 |
| ... with `--no-path-regularization` | 0.1122 |
| ... with both | 0.1258 |
| LightRT reference single scatter (clamped at 1 / raw) | 0.1347 / 0.1399 |

Two OSL mechanisms each remove energy from rough refraction:

1. **Path regularization.** `SimpleRaytracer` stores the sampled lobe roughness in
   `Ray::roughness`. `BsdfGlobals::regularize_roughness` then raises later lobes to
   `1 - (1 - r)(1 - path_roughness)`. On a roughness-0.7 sphere, the exit interface is shaded
   at roughness 0.91 (alpha 0.83) instead of 0.7 (alpha 0.49). This is a deliberate
   variance-reduction trade-off, but it is biased, and testrender cannot turn it off.
2. **Bounded visible normals for refraction** (`BSDLConfig::use_bvn_refraction = true`). The
   source says this skips microfacet normals that are valid only for refraction, and that "refraction will be
   biased for high roughness". The BSDL energy tables are generated with the same setting.

The dielectric's multiple-scattering factor `1 / (1 - E_ms)` renormalises the lobe, which
hides both losses in normal renders. They show up only when the compensation is disabled, or
when OSL is compared with an unbiased single-scatter renderer. With both mechanisms disabled,
OSL comes within about 7% of LightRT's single-scatter result. The remainder is consistent with
LightRT's firefly tail on this probe (`issues/lightrt/08`).

Suggested upstream change: a testrender option (as in patch 0004) to disable path
regularization for reference renders, and documentation of the BVN bias next to
`use_bvn_refraction`.
