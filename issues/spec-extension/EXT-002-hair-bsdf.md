# EXT-002 — Hair BSDF extensions for MaterialX

Status: **local draft, locally formalized, unsent** (2026-11-26). Author:
materialx-conformance project. Target: MaterialX 1.39 / OpenPBR Surface 1.1.2.
Registry: `EXT-002` in `verif/lean/HAIR_EXTENSIONS.md`. Definition library:
`materialx/hair/1.0/hair_defs.mtlx` (authored, see `PROVENANCE.md`).

## 1. Request

We request that MaterialX consider three **optional, additive** hair BSDF nodes. This is
not a request to add a hair BSDF in general: MaterialX 1.39 already specifies the native
`chiang_hair_bsdf`, `chiang_hair_roughness`, `deon_hair_absorption_from_melanin`, and
`chiang_hair_absorption_from_color` nodes (PBRSpec L797-831, L1292-1348, L2379-2477).
The request is limited to capabilities that exist in production renderers but have no
MaterialX node:

1. a certified-energy variant of the native Chiang hair BSDF;
2. an independent primary-reflection roughness (Blender/Cycles `m0_roughness` / `Coat`);
3. the microfacet-based Huang hair model for elliptical fibers (Blender/Cycles).

No appearance change is intended for item 1 at the native defaults; items 2 and 3 are
strictly opt-in.

## 2. Motivation

- The spec states that `$I_0$` is the modified Bessel function but does not define it
  (PBRSpec L2404-2407), the same underspecification class as LEAN-401 (noise) and
  LEAN-501 (cubic filtering). The shipped GLSL uses a numerical approximation and
  Blender/Cycles uses another; interchange of a `chiang_hair_bsdf` graph therefore does
  not determine a unique BSDF value.
- The cuticle remap from the normalized input to `[-π/2, π/2]` is described in prose but
  not given as a formula (PBRSpec L2383). The GLSL reference uses `α = π·c − π/2`.
- The two absorption utility nodes are specified only by port tables (PBRSpec L1328-1350);
  their equations exist only in the reference GLSL/OSL sources.
- Blender/Cycles exposes a separate primary-reflection roughness and a microfacet hair
  model. Materials using either cannot be represented natively in MaterialX.

The Lean denotation in `verif/lean/HairSpec/` supplies explicit formulas for all four
gaps, proves nonnegativity, the four-lobe energy identity, and the artist-facing falloff
properties. It is local evidence, not a claim about upstream behavior.

## 3. Proposed nodes

Defined verbatim in the authored library:

| Node | Purpose | Outputs |
|---|---|---|
| `lighttransport:certified_chiang_hair_bsdf_v1` | Drop-in `chiang_hair_bsdf` with a per-cell energy budget | `out: BSDF`, `albedo_upper: float`, `error_budget: float` |
| `lighttransport:chiang_hair_m0_bsdf_v1` | Chiang hair with `primary_reflection_roughness` | `out: BSDF` |
| `lighttransport:hair_huang_bsdf_v1` | Microfacet Huang hair, elliptical cross-section | `out: BSDF`, `albedo_upper: float` |
| `lighttransport:certified_fast_hair_bsdf_v1` | Error-bounded fast four-lobe approximation using fitted LUTs | `out: BSDF`, `albedo_upper: float`, `error_budget: float` |

`certified_chiang_hair_bsdf_v1` adds one uniform input `energy_budget` (default
`0.0015`) and denotes exactly the native four-lobe BCSDF. The only new contract is that
the evaluated sampled weights stay inside the certified per-cell bound. The other two
nodes have no budget contract in this draft; their `albedo_upper` outputs are diagnostic
only and must not be treated as proved bounds.

## 4. Normative denotation

The base BCSDF is the existing PBRSpec equation (L823-831):

```
f_c(ωi, ωo) = Σ_{p ∈ {R,TT,TRT,TRRT+}} t_p A_p M_p N_p
```

with the spec's cuticle tilt, longitudinal `M_p`, effective IOR `η'`, trimmed logistic
`N_p`, uniform `N_TRRT+`, and the geometric-series attenuation factors. The Lean modules
fix the series definition of `I₀`, the cuticle remap, and the absorption utility equations
explicitly; those are the denotations this extension requests.

Energy: for `F ∈ [0,1]` and `T ∈ [0,1]` with `F·T < 1`,

```
Σ_p A_p = F + (1−F)² T / (1−F T) ≤ 1
```

which is proved in `HairSpec/Attenuation.lean`. Each of `M_p`, `N_p` is nonnegative and
normalized on its azimuthal period, so the four-lobe response has nonnegative energy.

## 5. Conformance

A target conforms to `certified_chiang_hair_bsdf_v1` if, for every
`(v, s, eta, gamma_o)` cell, the evaluated lobe-weight vector lies within
`energy_budget` of the denotation above and reports an `albedo_upper` not below the
certified upper bound. The other two nodes require only the denotational equations.

## 6. Scope limits

This draft does **not** propose changes to the native `chiang_hair_bsdf`, OpenPBR, or any
`MtlxSpec` formalization. The separate `HairSpec` Lean library imports and reuses
`MtlxSpec.Bsdf` definitions but does not edit them. Nothing in this draft has been sent
upstream; no issue or pull request should be filed without explicit approval.
