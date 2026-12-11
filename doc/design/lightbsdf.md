# LightBSDF

LightBSDF is a surface model designed so that energy conservation follows from its structure.
Its MaterialX node is `lightbsdf_surface` (`materialx/lighttransport/1.0/lightbsdf_surface.mtlx`,
extension EXT-003). It uses OpenPBR parameter names, has no tables, and is total: every input
value, in range or not, gives a valid material.

Targets: virtual humans, scenes and objects reconstructed from photos, and authoring by
LLMs or agents. Hair is out of scope.

- Lean model and theorem: `verif/lean/MtlxSpec/Extension/LightBsdf.lean`
  (`MtlxSpec.LightBsdf.surface`, `lightBsdf_energy`).
- C reference: LightRT `examples/mtlxrender/lightbsdf.h` (header-only), test
  `tests/lightbsdf_furnace.c`.

## Parameters

| Input | Range | Meaning |
|---|---|---|
| `base_weight`, `base_color` | [0,1] | diffuse albedo; `base_color` is also the metal F0 |
| `base_metalness` | [0,1] | dielectric (0) to metal (1) |
| `specular_weight` | [0,1] | scales the dielectric F0 |
| `specular_roughness` | [0,1] | base interface roughness |
| `specular_ior` | [1.05,3] | dielectric index |
| `transmission_weight` | [0,1] | opaque (0) to glass (1) |
| `transmission_color`, `transmission_depth` | [0,1], ≥ 0 | tint of transmitted light |
| `subsurface_weight`, `subsurface_color`, `subsurface_radius` | [0,1] | diffuse (0) to subsurface (1) |
| `coat_weight`, `coat_color`, `coat_roughness`, `coat_ior` | as above | clear coat |
| `emission_luminance`, `emission_color`, `geometry_opacity` | | outside the scattering budget |
| `geometry_thin_walled` | bool | thin sheet: transmitted light is not bent |

Removed from OpenPBR in version 1.0: `base_diffuse_roughness`, `specular_color`, anisotropy,
thin film, fuzz, `coat_darkening`, transmission scatter and dispersion,
`subsurface_scatter_anisotropy`.

## Model

Clamps: weights and colours to [0,1]; `α = max(r², 1/64)`; index to [1.05, 3];
`F0(n) = ((n−1)/(n+1))²`; view cosine `μ ≥ 10⁻⁴`.

Layer order:

```
coat → mix(dielectric, metal; base_metalness)
dielectric = mix(specular → mix(diffuse, subsurface; subsurface_weight), glass; transmission_weight)
```

Lobes (all isotropic GGX with height-correlated Smith masking):

- **diffuse**: Lambert, albedo `base_weight · base_color`.
- **subsurface**: Lambert, albedo `subsurface_color`. A renderer may replace it by a volume
  walk whose per-scatter albedo is at most one.
- **specular**: GGX, Schlick Fresnel with `F0 = specular_weight · F0(specular_ior)`, `F90 = 1`.
- **metal**: GGX, Schlick Fresnel with `F0 = base_color`, plus a Lambert lobe of albedo
  `base_color · (1 − A_up(μ, α))`, which returns the energy the single-scattering lobe loses.
- **glass**: sample a visible microfacet, reflect with the exact dielectric Fresnel probability
  `F`, refract otherwise; both carry the weight `G2/G1`. Thin-walled: the refracted direction is
  the mirror image of the reflected one. Transmission is tinted by `transmission_color` at the
  surface when thin-walled or `transmission_depth = 0`, and by Beer absorption otherwise.
- **coat**: GGX, Schlick with `F0 = F0(coat_ior)`, scaled by `coat_weight`. What lies below is
  tinted by `lerp(1, coat_color, coat_weight)`.

Layering rule: a top lobe passes `max(0, 1 − U)` to what lies below, where `U` is a closed-form
upper bound of the top lobe's directional albedo:

```
U(α, F0, μ) = min(1, F0 · A_up(μ, α) + (1 − F0) · B_up(μ, α))
A_up = 1 − 0.85 α² μ / (0.52 α² + 0.09 α μ + 0.52 μ² + 0.25 μ + 0.0575 α + 0.076 α² μ)
B_up = 0.02 + (1 − μ)⁵ / (1 + (1.75 α + 9.5 α²) / (μ + 0.32))
```

Here `A` is the GGX albedo with Fresnel 1 and `B` the albedo with Fresnel `(1 − v·h)⁵`, so the
Schlick albedo is exactly `F0·A + (1−F0)·B`. The coat uses `coat_weight · U`.

## Energy

`lightBsdf_energy` (Lean): for any parameters, any sound bound `U`, either side of the surface
and any view above the horizon, the directional albedo of every colour channel, reflection plus
transmission, lies in [0, 1]. The proof uses only:

- each lobe has albedo at most one (GGX, Lambert: existing lobe theorems; glass:
  `uniformAlbedoResponse_unit`, the reflect-or-refract weight never exceeds one);
- `top + max(0, 1 − U)·base ≤ 1` whenever `U ≥ albedo(top)` (`EnergyLobe.boundLayer`);
- mixing and scaling by factors in [0,1] preserve the budget.

Status of the bound: the theorem is stated for any `SplitSumUpper` (a pair of functions with
the two soundness properties). That the formulas above are sound is currently checked
numerically only (quadrature on a 23 × 22 grid plus 140 random points, smallest margin about
0.001); the kernel-checked certificate is open work. The Lean thin-walled transmission tint
and Beer absorption are not modelled; both multiply by factors at most one.

## Authoring

`scripts/lightbsdf-authoring.py` is the authoring kit:

- `schema` prints a JSON schema with the range and a one-line meaning of every input;
- `presets` prints twelve starting points (skin, glass, water, gold, brushed aluminium, car
  paint, plastic, ceramic, leaf, cloth, stone, varnished wood);
- `check FILE` validates materials and warns about values the model will clamp;
- `convert FILE` maps OpenPBR parameters to LightBSDF and lists what was dropped;
- `mtlx FILE` writes materials as a MaterialX document.

## Measured behaviour (LightRT, `lightbsdf_furnace`)

- 400 random materials (inputs drawn from [−0.2, 1.2], both sides, views down to μ = 0.002):
  largest sampled albedo 1.00004 at a standard error near 10⁻³.
- White materials (all colours 1), where any deficit is model loss: mean loss 4.9 %. The largest
  losses are rough glass (0.30 at roughness 0.77, 0.50 thin-walled at roughness 1), which has no
  compensation lobe yet. Smooth and moderately rough materials lose under 5 %.
- Sampling cost: 282 ns per sample against 407 ns for the OpenPBR path in the same binary
  (coated partly metallic material, one core, random numbers included).

## Open items

1. Kernel-checked certificate for `A_up`, `B_up` (2-D interval run in `verif/rocq`).
2. Compensation for rough glass.
3. Generated response vectors (`Gen/Vectors/LightBsdf.lean`) and binding in `mtlx_eval.c`.
