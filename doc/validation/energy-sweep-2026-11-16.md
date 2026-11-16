# Directional-albedo energy sweep of the LightRT CPU BSDF (2026-11-16)

A white-furnace check that a single surface interaction never returns more energy than
arrives, per channel, over a grid of OpenPBR configurations, views and sides.

## Method

- **Quadrature** (roughness >= 0.3): a full-sphere midpoint rule through `bsdf_eval_lobes`
  (power: `f |cos|`), with `mu = 1 - t^2` node concentration, at 256-2,048 nodes and checked for
  convergence. Peaked lobes (roughness <= 0.1, or coat roughness 0.1) do not converge on a
  uniform grid, and their apparent excesses disappear with more nodes.
- **Sampler estimate** (any roughness): the per-channel mean of `bsdf_sample` throughput, an
  unbiased one-sample estimator, with 400,000-2,000,000 samples and the standard error reported. Cross-check: it agrees
  with converged quadrature to 1e-4 (0.98772 against 0.98782 for glass at roughness 0.4, mu 0.6;
  1.00696 against 1.0071 for white metal at roughness 0.3). Channels must be averaged separately;
  averaging the per-sample maximum channel overestimates when lobes trade off between channels.

## Bugs found and fixed (LightRT `bsdf.c`, vendored into LightUSD)

| Issue | Case | Before | After |
| --- | --- | ---: | ---: |
| `lightrt/07` | glass with thin film, per channel | 1.0784 | 0.9958 |
| `lightrt/09` | white base, transmission 0.5, seen from inside (TIR) | 1.4031 | 0.9935 |
| `lightrt/08` | rough glass furnace pixels > 1 (variance) | max 32 | 0 pixels > 1 |

## MaterialX fitted compensation (`materialx/03`), reference mode against conservative mode

| Configuration (worst case) | Reference | Conservative |
| --- | ---: | ---: |
| white metal, roughness 0.02, mu 0.1 | 1.0884 | 1.0000 |
| coat over white metal, roughness 0.1 | 1.0312 | 1.0004 |
| sheen over white metal, roughness 0.1 | 1.0311 | 1.0016 |
| full coat over glass, roughness 0.02 | 1.0249 | 1.0009 |
| glass with film, exiting, roughness 0.02 | 1.0222 | 1.0000 |
| white diffuse base, roughness 0.1 | 1.0204 | 1.0010 |
| white subsurface, roughness 0.1 | 1.0204 | 1.0010 |
| IOR 2.4, exiting, roughness 0.02 | 1.0170 | 1.0000 |
| diffuse with coat | 1.0160 | 0.9994 |
| diffuse with sheen | 1.0158 | 1.0000 |
| white base with film, roughness 0.02 | 1.0149 | 0.9948 |
| half-transmissive white, roughness 0.02 | 1.0111 | 1.0005 |

Reference mode keeps MaterialX parity, including its fitted compensation. Conservative mode
(`--energy-mode conservative`) drops that factor, attenuates layers by at least the sampled
specular albedo, and uses the certified shared scale on pure glass. Regression tests: `cert_energy`,
`film_energy`, `interior_energy`, `conservative_sweep` (16 materials, gate 1.003 + 3 sigma),
`f32_lobe_error` (LightRT; LightUSD `tool-lusdrender-mtlx-*`).

## Limits

The sampler estimate checks the BSDF as implemented, not an independent model. Values within
about 1e-3 of 1 are at the level of the sampled-albedo tables and the binary32 evaluation (measured
<= 2.56e-4 relative). The GPU shaders (Vulkan and CUDA) implement their own approximations and are not
covered. Parity checks there need hardware.
