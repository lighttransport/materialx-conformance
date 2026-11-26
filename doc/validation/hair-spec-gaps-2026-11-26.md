# Hair BSDF specification gaps — 2026-11-26

Local notes for the `HairSpec` formalization (commit `35da1e0`). These are
**observations**, not upstream submissions. MaterialX 1.39 natively specifies
`chiang_hair_bsdf` (PBRSpec L797-831, L2379-2477) and its absorption/roughness
utilities (L1292-1348), so no "add hair BSDF" extension is needed. EXT-002
(`issues/spec-extension/EXT-002-hair-bsdf.md`) is limited to additive
capabilities and a conformance profile.

## HAIR-GAP-001 — `I₀` is named but not defined

PBRSpec L2404-2407 says the longitudinal scattering function "uses the modified
Bessel function of the first kind `I₀`" and prints `I₀(cosθ_iᵖ cosθ_o / v)`
without defining it. The shipped GLSL uses a polynomial approximation
(`libraries/pbrlib/genglsl/mx_chiang_hair_bsdf.glsl`, `mx_hair_I0`) and
Blender/Cycles uses a different truncation
(`intern/cycles/kernel/closure/bsdf_principled_hair_chiang.h`, `bessel_I0`).
Two conforming targets can therefore evaluate the same `chiang_hair_bsdf`
differently. `HairSpec/Longitudinal.lean` fixes the convergent power series
`∑ (x²/4)ⁿ/(n!)²` as an explicit denotation. This is the same gap class as
LEAN-401 (noise) and LEAN-501 (cubic filter).

## HAIR-GAP-002 — cuticle remap has no formula in prose

PBRSpec L2383 states that `cuticle_angle` is "remapped from the input range
[0, 1] to [-π/2, π/2]" but does not give the mapping. The reference GLSL uses

```
alpha = cuticle_angle * M_PI - (M_PI / 2.0);
```

Blender/Cycles instead exposes the offset directly in radians (`Offset` in
`node_principled_hair_bsdf.osl`). `HairSpec/Basic.lean` records the GLSL remap
as an explicit model choice; the correspondence is `Offset = π·(c − 1/2)`.

## HAIR-GAP-003 — absorption utility nodes have no equations in the spec

PBRSpec L1328-1350 lists the ports of `deon_hair_absorption_from_melanin` and
`chiang_hair_absorption_from_color` but gives no equations. The denotations in
`HairSpec/Absorption.lean` are transcribed from the reference GLSL
(`mx_deon_hair_absorption_from_melanin`, `mx_chiang_hair_absorption_from_color`)
and the Cycles OSL node:

```
m        = -log(max(1 - concentration, 1e-4))
σ_melanin = max(m(1-r)(-log E) + m r (-log P), 0)

b(β)     = 5.969 - 0.215β + 2.532β² - 10.73β³ + 5.574β⁴ + 0.245β⁵
σ_color  = (log(clamp(color, 0.001, 1)) / b(β))²
```

`hairRoughnessFactor_pos` proves `b(β) ≥ 27/8` on `[0,1]` using an exact
Bernstein decomposition, so the divisor never vanishes in the authoring range.

## HAIR-GAP-004 — TRRT+ "shares the roughness of TRT" is ambiguous

PBRSpec L831 says the TRRT+ lobe shares the tint and roughness values of TRT.
Blender/Cycles uses `4·v` and the unmodified cuticle angle for TRRT+, which is
consistent only if `v` means the *base* variance and `4·v` is the shared
per-lobe value (`k_TRT² = 4`). `HairSpec/Bsdf.lean` makes this explicit:
`hairSampleV .TRRT = hairSampleV .TRT = k_TRT² · v` and
`hairSampleThetaI .TRRT = thetaI`.

## Validation status

No issue or pull request has been filed with MaterialX. These notes and the
EXT-002 draft stay local until explicitly approved for submission.
