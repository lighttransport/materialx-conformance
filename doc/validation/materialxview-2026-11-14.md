# MaterialXView CPU reference comparison — 2026-11-14

## Result

The conformance image suite passes 63/63 scenes against MaterialX 1.39.6
`MaterialXView` and LightUSD's CPU MaterialX path tracer. The 63 include 48
controlled node/material cases and 15 official example materials. RMSE is
computed in linear RGB over a masked central sphere region after decoding the
8-bit sRGB reference. The thresholds are RMSE ≤ 0.02 and absolute per-channel
mean error ≤ 0.01.

| Official example | Material | Linear RMSE |
| --- | --- | ---: |
| OpenPBR default | `Default` | 0.003031 |
| OpenPBR carpaint | `Car_Paint` | 0.013254 |
| OpenPBR glass | `Glass` | 0.009517 |
| OpenPBR velvet | `Velvet` | 0.000808 |
| Standard Surface default | `Default` | 0.003179 |
| Standard Surface gold | `Gold` | 0.002625 |
| Standard Surface glass | `Glass` | 0.009449 |
| Standard Surface plastic | `Plastic` | 0.005290 |
| Standard Surface carpaint | `Car_Paint` | 0.011781 |
| Standard Surface velvet | `Velvet` | 0.002997 |
| Standard Surface copper | `Copper` | 0.006488 |
| Standard Surface thin film | `ThinFilm` | 0.001562 |
| USD Preview default | `USD_Default` | 0.001655 |
| USD Preview gold | `USD_Gold` | 0.002518 |
| USD Preview plastic | `USD_Plastic` | 0.004965 |

OpenPBR and Standard Surface glass use two path bounces so a ray can enter and exit the sphere;
other cases use one. All scenes use 128×128, a uniform white environment,
fixed camera and seed, 256 reference environment samples, and 1,024 LightUSD
path samples. The comparison runner is
[`scripts/materialx_view_compare.py`](../../scripts/materialx_view_compare.py).

## USD Preview fix

The official USD Preview default exposed an evaluator bug: `useSpecularWorkflow`
defaults to zero, so MaterialX uses metalness workflow and ignores the nodedef's
black `specularColor`. LightRT had applied that black value anyway, eliminating
dielectric Fresnel. The evaluator now reads `specularColor` only for explicit
specular workflow and retains white dielectric tint in metalness workflow.
Evaluator checks cover both branches. LightRT commit `6b7db50`; the affected
golden was refreshed in `3d586f6`. A later BSDF fix avoids counting the same
dielectric Fresnel reflection in both the Standard Surface specular and
transmission samplers; Standard glass changed from RMSE 0.046249 to 0.009449.
Its regression failed before the fix and is in LightRT commit `6222caa`.

## Known differences

Optional `--include-known-differences` mode reproduces these two materials
without making them part of the passing gate:

| Official example | Linear RMSE | Channel mean (R, G, B) | Observation |
| --- | ---: | --- | --- |
| OpenPBR pearl | 0.032038 | (−0.034867, −0.029095, −0.026284) | Subsurface approximation is the main measured contributor |
| Standard Surface jade | 0.009777 | (−0.002449, −0.014348, −0.006736) | Green bias exceeds the 0.01 limit |

The optional diagnostic reports `KNOWN-DIFFERENCE` for pearl and jade and exits
successfully when the images can be produced. It does not weaken the 63-scene
pass criteria.
A parameter ablation of OpenPBR pearl supports the subsurface diagnosis: setting
`subsurface_weight=0` reduces RMSE to 0.010355 with near-zero channel bias;
setting `thin_film_weight=0` leaves RMSE at 0.032170, while disabling coat
increases it to 0.047416. The simplified diffuse approximation still misses the
full subsurface closure, so the unmodified official material remains outside the
gate. Jade's cause remains unresolved. See [the LightRT finding](../../issues/lightrt/05-materialxview-official-materials.md).

## Verification

- Full conformance CTest: 37/37 passed, no skips, 175.22 seconds.
- LightRT `make test`: passed, including 75/75 node-truth cases.
- LightUSD MaterialX CTest selection: 22/22 passed, with 3 environment-dependent skips.
- LightRT golden check: 26/26 passed; USD Preview default plus the Standard Surface glass, glTF glass and chess reference PNGs were refreshed.
- LightRT Lean replay: 1,467 vectors, zero failures, known differences or unexpected passes.
- `node pages/build.mjs`: clean.

The MaterialX OSL `testrender` executable is unavailable on this host; OSL parity
remains unverified. These CPU comparisons do not establish GPU parity.
