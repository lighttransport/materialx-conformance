# MaterialX PBR specification: the cuticle tilt makes `chiang_hair_bsdf` reflect more energy than it receives

Status: draft for upstream (unsent); registry entry HAIR-006 (`verif/lean/HAIR_ISSUES.md`).
Observed against the specification text `MaterialX.PBRSpec.md` of MaterialX 1.39, "Chiang hair BSDF"
(about L2379-2477).

The specification evaluates the longitudinal lobe of `R`, `TT` and `TRT` at a tilted incident angle

    θ_i^p = θ_i + (2 - 3p) α,    α = π · cuticle_angle - π/2

and uses the unmodified `θ_i` for `TRRT+`. `M_p(θ_i, θ_o)` is normalized in `θ_i` over the sphere
(`∫ M_p cos θ_i dθ_i = 1`), but nothing renormalizes the shifted lobe, so
`I_p(θ_o) = ∫_{-π/2}^{π/2} M_p(θ_i + s_p, θ_o) cos θ_i dθ_i` differs from 1 for `α ≠ 0`.

With `σ_a = 0` and unit tints the lobe attenuations telescope to 1, so the white-furnace value is
`E(θ_o, h) = Σ_p A_p(F, 1) · I_p(θ_o)`, which should be 1. It is not:

| setting | E |
| --- | --- |
| roughness 0.8, cuticle 0.55 (`α = π/20 ≈ 0.157`), `θ_o = 0.65`, `h = 0.7`, `η = 1.55` | proved `1.10 < E < 1.12`; 1.109955 measured in a renderer |

Per lobe at that setting: `I_R ≈ 0.893`, `I_TT ≈ 1.135`, `I_TRT ≈ 1.053`. The transmitted lobe dominates the
sum, so the gain is about 11%. The cuticle default 0.5 (`α = 0`) is unaffected.

The bound is a machine-checked Lean proof (`verif/lean/HairSpec/TiltFurnaceRenderer.lean`,
`hairWhiteFurnace_tilt_cfg5`). It encloses each `I_p` with kernel-checked Riemann sums and uses no unproved
assumptions. `hairIncidentAlbedo_tilt_gt_one` and `hairIncidentAlbedo_tilt_moderate_gt_one` show the excess
at other settings.

Proposed wording: state that the tilted lobes are not energy-preserving, or divide each tilted `M_p` by
`I_p(θ_o)`. Either way, implementations would know whether a furnace value above 1 is intended.
