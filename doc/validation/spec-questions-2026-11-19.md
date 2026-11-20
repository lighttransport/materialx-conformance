# Open MaterialX / OpenPBR specification questions — 2026-11-19

This note consolidates resume open items 3 and 6, plus the questions raised by the
2026-11-19 GPU furnace sweep ([gpu-furnace-2026-11-19.md](gpu-furnace-2026-11-19.md)). Each
entry gives the question, the readings involved, how this repository models it today, and
the evidence. None of the drafts below have been sent upstream.

## 1. Transmission Fresnel applied twice (`issues/materialx/02`)

- **Question.** Does OpenPBR glass attenuate transmission by `(1 - F)` once or twice?
- **Readings.** The `open_pbr_surface.mtlx` graph is
  `layer(top = dielectric_bsdf(R), base = dielectric_bsdf(T))`. The layer applies `1 - E_R`,
  and the T lobe applies its own `1 - F`. Under the physical reading, the interface Fresnel
  appears once.
- **Model.** LightRT and LightUSD default to `--layering physical`. `--layering graph`
  reproduces the graph as a diagnostic.
- **Evidence.** Graph emulation gives 0.1287, and OSL gives 0.1258.

## 2. GGX albedo fit at the mirror limit (`issues/materialx/03`)

- **Question.** The energy-compensation fit gives `Ess = 0.918` at alpha -> 0 and grazing
  view, where it should give 1. A white conductor then gains up to 8.9%. Should the fit be
  constrained at alpha = 0?
- **Model.** The reference fit is kept in reference mode. `--energy-mode conservative`
  drops it.
- **New.** The LightUSD GPU path tracers now apply the same fit (to their conductor lobes,
  for parity). Their furnace means stay at or below 1 because the sweep's roughness values
  are all at least 0.2.

## 3. Thin film on Schlick substrates (`issues/materialx/04`, new)

- **Question.** In `mx_fresnel_airy`, the `FRESNEL_MODEL_SCHLICK` branch sets
  `R23p = R23s = 0.5 f`. It then averages the two polarizations again. Is the halving
  intended?
- **Discriminator.** An optically absent film (`thin_film_ior = 1`) should leave the
  substrate unchanged. The function returns `0.5 f` instead.
- **Model.** The CPU reference ports the function verbatim, so a filmed white metal measures
  0.50 in the furnace. The GPU tracers do not halve.
- **Suggested reading.** Use `R23p = R23s = f`.

## 4. What the opaque fraction of a transmissive base means from inside (`issues/lightrt/09`)

- **Question.** Once a path is inside a partially transmissive dielectric, does the
  `(1 - transmission_weight)` opaque base reflect diffusely back into the volume, or is it
  invisible from the inside?
- **Model.** LightRT gives the interior diffuse lobe priority over total internal reflection
  (lightrt/09). The specification text does not settle this.

## 5. Coat darkening: which quantity it multiplies (new)

- **Question.** OpenPBR defines `base_darkening = (1 - Kcoat)/(1 - Ebase Kcoat)`, mixed by
  `coat_weight * coat_darkening`. Does it multiply the whole base-layer throughput (diffuse
  plus base specular), or only the base albedo?
- **Readings.** The `.mtlx` graph multiplies the base BSDF closure, which is what LightRT's
  `bsdf.c` does. The LightUSD GPU tracers now apply it to the base-layer throughput as well.
- **Evidence.** For a white base, both readings give exactly 1. For a 0.5 gray base under a
  full coat, the furnace gives 0.309 on the CPU and 0.315 on the GPUs (it was 0.361 before the
  throughput change and the `coat_ior` default fix). The remaining difference is a renderer gap; the specification is clear here.
- **Status.** Recorded as a remaining GPU parity gap, not a specification issue. A
  consequence of this work: an unauthored `coat_darkening` now takes the nodedef default 1.0
  on every renderer. Before the fix, the HIP kernel ignored authored values and used a fixed
  0.8 darkening.

## 6. Backside and spectral thin film (open item 6)

- **Question.** MaterialX defines thin-film interference for front-side reflection only. It
  does not say what a film does for rays leaving a dielectric (backside), or whether film
  colour is computed spectrally or with the three-sample XYZ fit.
- **Model.** The patched OSL reference implements front-side film only. LightRT's
  conservative film model, which is proved passive, is channel-wise. Backside film is
  unmodeled everywhere, so no gate depends on it.

## 7. GPU fuzz energy (new, implementation)

At 2048 spp, white fuzz over a white base measures 1.0012 ± 0.0003 on VK and
1.0016 ± 0.0002 on HIP, against 0.9993 on the CPU. The analytic sheen albedo,
`(0.5 + 0.5 r)/21`, used for layering matches the integral of the GPU sheen lobe, so the
model itself conserves energy. The small excess, about 0.15%, therefore points to the
estimator, not the specification. It is recorded as an open GPU finding.
