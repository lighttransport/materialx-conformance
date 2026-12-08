# Draft upstream report: OpenPBR glass applies the dielectric Fresnel factor twice

Draft only: not yet sent. Target: MaterialX (`libraries/bxdf/open_pbr_surface.mtlx`) and/or the
OpenPBR specification.

## Summary

In the MaterialX graph for `open_pbr_surface`, light refracted through a dielectric interface
is weighted by the Fresnel transmittance twice:

1. once inside the T-mode `dielectric_bsdf` (the microfacet BTDF carries `1 - F(o·m)`), and
2. once more by the `layer` node, which scales its base by the R-mode top's throughput
   `1 - E_R(view)`.

Transmitted energy is therefore about `(1 - E_R)(1 - F)` per interface instead of `1 - F`.
At IOR 1.6, a smooth interface loses about 5 % of its energy, and a solid glass sphere about
10 %. OpenPBR describes a single dielectric interface, which should lose nothing.

## Where it happens

```
dielectric_base = layer(top  = dielectric_bsdf(scatter_mode = "R"),
                        base = mix(dielectric_bsdf(scatter_mode = "T") [+ volume], opaque_base))
```

- GLSL: the T branch returns `mx_surface_transmission` (environment radiance with
  `refraction = true`, weighted by `FG = 1 - F`), and `layer` then multiplies by the R top's
  `throughput = 1 - dirAlbedo`.
- OSL/BSDL: the T-only dielectric lobe weights refraction by `Ft = 1 - F`, and closure layering
  multiplies by the R lobe's albedo-based filter.

## Evidence

**Analytic.** On a smooth interface, the R top has albedo `F` and the BTDF transmits `1 - F`.
The graph conserves `F + (1 - F)²`, which falls short of 1 by `F (1 - F)`. With `F = 0.053`
(IOR 1.6), the loss is 0.050191. This is proved in a Lean 4 / Mathlib formalization of the
MaterialX PBR specification (theorems `openPbrGlass_transmitted_energy`,
`openPbrGlass_double_fresnel_loss`, `smoothInterface_double_fresnel_ior16`).

**Rendered.** The probe is a smooth transmissive sphere at IOR 1.6 in a uniform white
environment. The fitted exposure of the OSL reference relative to a single-Fresnel renderer:

| `specular_weight` | 0 | 0.25 | 1 |
| --- | ---: | ---: | ---: |
| fitted exposure | 1.0068 | 0.9624 | 0.8864 |

When the extra `1 - specular_weight · E_R` factor is added to the single-Fresnel renderer,
smooth glass at full specular weight goes from about 11 % dark to about 1 %.

## Proposed resolutions

Either one restores the single-interface behaviour:

1. Specify that a T-mode `dielectric_bsdf` used as the base of a `layer` whose top is the
   matching R-mode `dielectric_bsdf` does not apply the Fresnel factor, since the layer already
   accounts for it.
2. Build the OpenPBR glass interface from a single `dielectric_bsdf(scatter_mode = "RT")`
   instead of layering R over T.

Option 2 needs no change to node semantics and matches how OpenPBR describes the interface.
