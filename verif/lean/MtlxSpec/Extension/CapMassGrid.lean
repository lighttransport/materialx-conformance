import Mathlib
import MtlxSpec.Extension.CapMassFacts
import MtlxSpec.Extension.CapMassCells

/-!
EXT-SUPPORT: EXT-001 — the statement every generated cap-mass cell proves.

`CellBound α μ`: for any probability-space model `Ω` whose sampling coordinates
`Y = (u2, ψ)` are uniform on `[0,1] × [0,π]`, the measure of the bad set
`{incidence cosine < 10⁻³}` is at most `cellMassBudget`.  The incidence cosine depends on
`(α, μ)` only (the relative IOR does not enter the slice), so one cell certificate serves
every `η`.

No `sorry`, no project axiom, no `native_decide`.
-/
universe u

namespace MtlxSpec.LobeError

open MeasureTheory Set

/-- The per-cell bad-set bound at roughness `α`, view cosine `μ`, threshold `ρ = 1/1000`. -/
def CellBound (α μ : ℚ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) {Y : Ω → ℝ × ℝ}, Measurable Y →
    m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) →
    (m {ω | BadAt (α : ℝ) (μ : ℝ) ((1 / 1000 : ℚ) : ℝ) (svOf μ) (sxOf α μ) (szOf α μ)
      (Y ω).1 (Y ω).2}).toReal ≤ (cellMassBudget : ℝ)

end MtlxSpec.LobeError
