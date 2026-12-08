# OpenPBR glass in the MaterialX graph applies the dielectric Fresnel twice

Status: open (spec-level finding), 2026-11-16, MaterialX `9176de82`
(`libraries/bxdf/open_pbr_surface.mtlx`, `pbrlib/genglsl`). Not sent upstream.

## Graph structure

`open_pbr_surface` builds the dielectric base as

    dielectric_base = layer(top = dielectric_bsdf(scatter_mode = "R"),
                            base = mix(dielectric_bsdf(scatter_mode = "T") [+ volume], opaque_base))

The PBR spec defines `layer` by albedo scaling: the base is weighted by the top's throughput
`1 - E_R(view)`. It also says that in T mode `dielectric_bsdf` "uses the microfacet BTDF",
and the Walter BTDF already carries `1 - F(o.m)` per microfacet. Both implementations follow
both rules:

- **GLSL reference:** the T branch returns `mx_surface_transmission`, i.e.
  `mx_environment_radiance` with `fd.refraction = true`, whose weight is `FG = 1 - F`
  (`mx_environment_fis.glsl`). The `layer` then multiplies by the R top's
  `throughput = 1 - dirAlbedo`.
- **OSL / BSDL:** the T-only `DielectricLobe` weights refraction by `Ft = 1 - F`, and the
  closure layering multiplies by the R lobe's `filter_o` (`E_ms`).

Transmitted energy is therefore about `(1 - E_R) (1 - F)` per interface instead of `1 - F`.
For glass at IOR 1.6 (F0 ~ 0.053), that is an extra loss of about 5% per interface, and about 10% through
a solid sphere.

## Evidence

The OSL comparison probes (`scripts/osl_image_compare.py --probe-transmission-ior`: smooth
transmissive sphere at IOR 1.6, uniform white environment) give a fitted exposure between
LightRT and OSL that follows the weight of the R top layer:

| `specular_weight` | 0 | 0.25 | 1 |
| --- | ---: | ---: | ---: |
| fitted exposure | 1.0068 | 0.9624 | 0.8864 |

LightRT applies `1 - F` once, per microfacet, with reflection as a separate lobe. With the top
layer off, the two renderers agree. On the rough probe (roughness 0.7), with OSL's biased
refraction removed (`issues/osl/03`) and LightRT's fitted reflection factor dropped, the
frame means are 0.1258 (OSL) and 0.1370 (LightRT). The ratio 0.918 is consistent with an extra factor of
about 0.955 at each of the two interfaces.

## Question for the spec

Either T-mode `dielectric_bsdf` should exclude the Fresnel factor when used as the base of a
dielectric layer, or the OpenPBR graph should use a single `dielectric_bsdf(scatter_mode =
"RT")` for the glass interface. Otherwise glass loses energy that the OpenPBR model, a single
dielectric interface, does not lose. LightRT keeps the physical single-Fresnel behaviour. Its
deviation from the reference graph on transmissive materials is therefore intentional, and
this finding records why.

## Quantitative confirmation (2026-11-16)

Emulation experiment, not kept in the code: LightRT's transmission (evaluation and
sampling) was multiplied by the graph's extra layering factor `1 - E_R(view)`, using
MaterialX's fitted reflection albedo `(a f0 + b) comp`, as the `layer` node does. On the rough
probe (IOR 1.6, roughness 0.7, white furnace sphere), the frame mean drops from 0.1394 to
**0.1287**, against OSL's 0.1258 with its biased refraction removed. The residual gap shrinks from
about 10% to 2.3%. The double application of Fresnel therefore accounts for most of the remaining
LightRT/OSL difference. After the experiment, the restored LightRT binary reproduces the baseline
render byte for byte.

## Graph-faithful LightRT mode (2026-11-17)

LightRT `ae1d0e2` adds `mtlxrender --layering graph`. It multiplies refracted throughput, in
evaluation and sampling, by the graph's `layer` throughput `1 - specular_weight E_R(view)`, with
`E_R = (a F0 + b) comp` MaterialX's fitted directional albedo. The default `physical` mode is
unchanged. Same probes, patched testrender with `--bsdl-single-scatter --no-path-regularization`:

| Probe (IOR 1.6) | Fitted exposure, physical | Fitted exposure, graph |
| --- | ---: | ---: |
| smooth, specular weight 0 | 1.0068 | 1.0068 |
| smooth, specular weight 0.25 | 0.9624 | 0.9691 |
| smooth, specular weight 1 | 0.8864 | **0.9892** |
| rough 0.7, specular weight 1 | 0.7999 | 0.8627 |

With the graph's second Fresnel factor reproduced, smooth glass at full specular weight goes from
11% dark to 1%. This confirms the double application of Fresnel directly. The rough residual is mostly OSL's biased
refraction (`issues/osl/03`), which only the experimental OSL build removes.

## Formal statement (2026-12-08)

The finding is now a machine-checked theorem in the Lean model (`verif/lean/ISSUES.md`,
row **LEAN-702**, `MtlxSpec/OpenPBRTransmission.lean`):

- `openPbrGlass` models the graph's glass interface: the R-mode `dielectric_bsdf` (response
  `r`, throughput `1 - E_R`) is layered with `layerBsdf` over the T-mode BTDF `k`, whose
  energy already includes the per-microfacet `1 - F`.
- `openPbrGlass_transmitted_energy`: the transmitted part integrates to `(1 - E_R) ∫ k`.
- `openPbrGlass_double_fresnel_loss`: for `E_R > 0` and `∫ k > 0`, the graph transmits
  strictly less than the single interface `∫ k`.
- `smoothInterface_double_fresnel_energy`: on a smooth interface (`E_R = F`, `∫ k = 1 - F`),
  the graph conserves `F + (1 - F)²`, which falls short of 1 by exactly `F (1 - F)`.
- `smoothInterface_double_fresnel_ior16`: at IOR 1.6 (`F = 0.053`), the loss is
  `50191 / 10⁶ ≈ 5.0 %` per interface. That matches the measured factor of about 0.955 per
  interface above.

`openPbrGlass_budget` also proves that the graph never creates energy. The defect is a loss,
not a conservation violation. A draft report for upstream is in
`02-upstream-draft.md`.
