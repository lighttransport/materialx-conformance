# Path-traced hair shading does not use the MaterialX `chiang_hair_bsdf`

Status: fixed on branch `mtlx-conformance`. `common/renderer.cc` now calls
`evalChiangHair` (MaterialX model) for hair materials; `evalHair` remains only for
`sampleHair`, which the light loop does not use.

`common/hair_bsdf.hh::evalHair` is a Marschner-style model. It differs from
MaterialX 1.39 `chiang_hair_bsdf` (PBRSpec L2379-2477) in several ways:

- the longitudinal term is a normalized Gaussian in `θ`, not
  `M_p = exp(-sinθᵢ sinθₒ/v) I₀(cosθᵢ cosθₒ/v) / (2v sinh(1/v))`;
- Fresnel is Schlick's approximation, not the dielectric reflectance at
  `cosθₒ cosγₒ`;
- the azimuthal terms are Gaussians with fixed centers `0, π, 2γ`, not the trimmed
  logistic around `Φ_p(γₒ, γₜ)`;
- the transmittance uses fixed chords of `2c`/`4c` with no `cosθₜ`
  (`sinθₜ = sinθₒ/η`) and no effective index `η'`;
- there is no TRRT+ lobe, so the attenuation chain does not telescope to the
  energy bound HairSpec proves.

`common/hair_chiang.hh` (branch `mtlx-conformance`) is a header-only, double
transcription of the HairSpec model. ctest `lightrt_hair_replay` checks it
against the 351 HairSpec golden vectors, with a worst relative error of 3.5e-16.
The renderer entry point `chiangEval(params, T, N, Wi, Wo)` derives `θ_i`, `θ_o`, `φ`,
`γ_o` (from the normal's azimuth, `h = sin γ_o`) and `γ_t` (from `η'`), and sums the
four lobes with their own `Φ_p`. ctest `lightrt_hair_geometry` checks it against the
spec sum from known angles (worst rel 1.1e-13) and with a white furnace (`|E-1| ≤ 7.4e-8`).
LightRT's `hair_*` fields map to node inputs through `chiang_hair_roughness`
(`scale_TT = 0.5`, `scale_TRT = 2`), `cuticle = 0.5 + degrees/180`, unit tints.

Sampling: `chiangSample`/`chiangPdf` draw the lobe by tinted attenuation, `θ_i^p`
exactly from `M_p` and `φ` from the trimmed logistic about `Φ_p`. Hair curves under
an environment map now use them with balance-heuristic MIS; before, they were lit
through the surface BRDF with an `N·L > 0` gate. `lightrt_hair_geometry` checks
the pdf integrates to 1 (no tilt; `< 1` with tilt, where tilted samples can leave
the sphere), that `E[f/pdf]` matches the quadrature of `f` (worst rel 6.4e-4) and
that sample histograms match the pdf (worst bin z 4.0 over 4×576 bins).

Remaining: no MaterialX loader populates `chiang_hair_bsdf` inputs (tints, per-lobe
roughness) directly; the legacy `sampleHair` is unused.

Reproduce:

```sh
cmake -S . -B build -DLIGHTRT_ROOT=/path/to/lightrt && cmake --build build --target lightrt_hair_replay lightrt_hair_geometry
ctest --test-dir build -R lightrt_hair -V
```
