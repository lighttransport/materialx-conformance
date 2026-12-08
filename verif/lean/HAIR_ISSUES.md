# Hair BSDF findings registry (`HAIR-00x`)

This registry is deliberately separate from `ISSUES.md`: `SPEC-ISSUE: LEAN-*`
rows are checked by `scripts/check-lean-issues.sh` against the `MtlxSpec`
model, while the hair formalization is a standalone library owned by this goal.
Tags here are `SPEC-ISSUE: HAIR-NNN` in `verif/lean/HairSpec/`.

Status values mirror `ISSUES.md`: `note` (underspecification), `candidate`
(read off a reference source), `derived` (proved/evaluated in the model),
`confirmed` (reproduced against the reference library).

| id | decl | spec | claim / defect | kind | status |
|---|---|---|---|---|---|
| HAIR-001 | `hairBesselI0` | PBRSpec L2404-2407 | `I₀` is named and used in `M_p` but never defined; no integral identity is given. Exact normalization remains unproved; a rigorous pointwise fallback bound is in `HairSpec/I0Bound.lean`. | spec-gap | note |
| HAIR-002 | `hairCuticleAngle` | PBRSpec L2383 | The remap of `cuticle_angle` from `[0,1]` to `[-π/2,π/2]` is described in prose but not given as a formula; reference GLSL uses `α = π·c − π/2`. | spec-gap | derived |
| HAIR-003 | `hairAbsorptionFromMelanin`, `hairAbsorptionFromColor` | PBRSpec L1328-1350 | Both utility nodes are specified only by port tables; equations exist only in the shipped GLSL/OSL sources. | spec-gap | candidate |
| HAIR-004 | `hairSampleV`, `hairSampleThetaI` | PBRSpec L831 | "TRRT+ shares the tint and roughness of TRT" is ambiguous; Blender/Cycles uses `4v` and the unmodified cuticle angle for TRRT+. | spec-gap | derived |
| HAIR-005 | `hairAttenuation_TRRT` | PBRSpec L2470-2477 | The TRRT+ factor divides by `1 − F·T` but the spec gives no value at `F·T = 1` (reachable at grazing with zero absorption). The model adopts Lean's totalized division (`0`), making the four-lobe sum exactly 1 there. | spec-gap | note |
| HAIR-006 | `hairWhiteFurnace_tilt_cfg5`, `hairIncidentAlbedo_tilt_gt_one` | PBRSpec L2391-2400 | The cuticle tilt shifts `θ_i` inside `M_p` without renormalizing, so `∫ M_p cos θ_i` over incident directions is not 1 and the lossless white furnace exceeds 1: proved `1.10 < E < 1.12` at roughness 0.8, cuticle 0.55 (`α = π/20`), `θ_o = 0.65`, `h = 0.7`, `η = 1.55` (LightRT measures 1.109955). Draft upstream report: `issues/materialx/05-hair-cuticle-tilt-energy-gain.md`. | spec-defect | derived |

All six rows stay local; no upstream issue has been filed (HAIR-006 has an unsent draft). The authoritative
local notes are `doc/validation/hair-spec-gaps.md` and
`doc/validation/hair-i0-normalization.md`.
