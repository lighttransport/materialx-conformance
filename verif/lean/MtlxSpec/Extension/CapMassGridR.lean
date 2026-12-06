import Mathlib
import MtlxSpec.Extension.CapMassFactsR
import MtlxSpec.Extension.CapMassTreeR
import MtlxSpec.Extension.CapMassCells

/-!
EXT-SUPPORT: EXT-001 — the statement every generated *region* cap-mass cell proves.

`CellBoundR all alh mul muh`: for every `(α, μ)` with `all ≤ α ≤ alh`, `mul ≤ μ ≤ muh` and every
model whose sampling coordinates are uniform on `[0,1] × [0,π]`, the bad-set mass (incidence cosine
`< 10⁻³`) is at most `cellMassBudget`.

No `sorry`, no project axiom, no `native_decide`.
-/
universe u

namespace MtlxSpec.LobeError

open MeasureTheory Set

def CellBoundR (all alh mul muh : ℚ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) {Y : Ω → ℝ × ℝ}, Measurable Y →
    m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) →
    ∀ α μ : ℝ, (all : ℝ) ≤ α → α ≤ alh → (mul : ℝ) ≤ μ → μ ≤ muh →
    (m {ω | BadAt α μ ((1 / 1000 : ℚ) : ℝ) (svOf μ) (sxOf α μ) (szOf α μ)
      (Y ω).1 (Y ω).2}).toReal ≤ (cellMassBudget : ℝ)

end MtlxSpec.LobeError
