import MtlxSpec.Extension.LightBsdfWeights
import MtlxSpec.Binary32Finite

/-! EXT-SUPPORT: EXT-003 — finite binary32 evaluation without contraction. -/
namespace MtlxSpec.LightBsdf
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- SPEC: MaterialX.PBRSpec.md L375-389. One nearest-even rounding per
literal and operation on finite inputs in the renderer's normal range. -/
def round32 (x : Rat) : Rat := Binary32.value (Binary32.roundRat x).bits

/-- SPEC: MaterialX.PBRSpec.md L375-389. Evaluation order of lightbsdf_a_upper_raw
for binary32 inputs, with separate multiply and add instructions. -/
def aRaw32 (α μ : Rat) : Rat :=
  let t := max 0 (round32 (α - round32 (7/25)))
  let view := round32 (μ / round32 (μ + round32 (31/50)))
  let rough := round32 (round32 (t*t) / round32 (t + round32 (3/40)))
  round32 (1 - round32 (round32 (round32 (113/100) * view) * rough))

/-- SPEC: MaterialX.PBRSpec.md L375-389. The other Schlick endpoint.
Preserve the left-associated products of lightbsdf_b_upper. -/
def bRaw32 (α μ : Rat) : Rat :=
  let o := round32 (1-μ)
  let o2 := round32 (o*o)
  let poly := round32 (round32 (round32 (17/1000) + round32 (round32 (11/250)*o)) +
    round32 (round32 (61/500)*o2))
  let num := round32 (round32 (round32 (round32 (29/25)*o2)*o2)*o)
  let scale := round32 (round32 (round32 (37/50)*α) +
    round32 (round32 (round32 (77/10)*α)*α))
  let denom := round32 (1 + round32 (scale / round32 (μ + round32 (87/1000))))
  round32 (poly + round32 (num/denom))

/-- SPEC: MaterialX.PBRSpec.md L375-389. Grazing ramp and cap. -/
def cap32 (μ raw : Rat) : Rat :=
  min 1 (max (clamp01Q (round32 (2 - round32 (64*μ)))) raw)

/-- SPEC: MaterialX.PBRSpec.md L375-389. White compensation bound. -/
def whiteUpper32 (α μ : Rat) : Rat := cap32 μ (aRaw32 α μ)

/-- SPEC: MaterialX.PBRSpec.md L375-389. General Schlick bound. -/
def albedoUpper32 (α f μ : Rat) : Rat :=
  cap32 μ (round32 (round32 (f*aRaw32 α μ) + round32 (round32 (1-f)*bRaw32 α μ)))

/-- Neither precision dominates. These compare two upper-bound formulas,
not the computed value against the physical albedo. -/
theorem whiteUpper32_below : whiteUpper32 1 1 + 3/100000000 < whiteUpperQ 1 1 := by
  rw [show whiteUpper32 1 1 = 2286555/4194304 by decide +kernel]
  decide +kernel

theorem whiteUpper32_above : whiteUpperQ 1 (1/2) < whiteUpper32 1 (1/2) := by
  rw [show whiteUpper32 1 (1/2) = 2814593/4194304 by decide +kernel]
  decide +kernel

theorem albedoUpper32_below : albedoUpper32 (1/2) 0 (1/2) < albedoUpperQ (1/2) 0 (1/2) := by
  rw [show albedoUpper32 (1/2) 0 (1/2) = 10319105/134217728 by decide +kernel]
  decide +kernel

end MtlxSpec.LightBsdf
