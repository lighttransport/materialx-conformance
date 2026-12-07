# Path-traced hair shading does not use the MaterialX `chiang_hair_bsdf`

Status: observed; a spec-exact kernel is added beside the existing one, but the
renderer is not switched to it.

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
Proposed follow-up: when a curve material comes from MaterialX `chiang_hair_bsdf`,
evaluate it with `chiangResponse`, and keep `evalHair` for the legacy
`hair_*` OpenPBR parameters.

Reproduce:

```sh
cmake -S . -B build -DLIGHTRT_ROOT=/path/to/lightrt && cmake --build build --target lightrt_hair_replay
ctest --test-dir build -R lightrt_hair_replay -V
```
