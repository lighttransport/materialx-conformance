import Mathlib
import MtlxSpec.Extension.CertifiedCapMass
import MtlxSpec.Extension.CertifiedCapMassFromWeights

/-!
EXT-SUPPORT: EXT-001 — cell-indexed cap-mass bounds.

`CertifiedCapMass.sampling_energy_alpha015_certified` uses one global bad-set
mass bound, `capMassBound = 1/100000`, measured for the α = 0.15, μ = 1/16 cell.
This module makes the premise cell-indexed: a `CellMassCert` carries the cell's
coordinates and its own bad-set mass bound, and `sampling_energy_cell` concludes
`v ≤ 1` from that cell's bound alone (via the same split-budget arithmetic).

The shipped table (`doc/validation/cert_cap_mass_cells.json`, produced by
`scripts/lobe-error/certify_cap_mass_cells.py`) records the measured sliver mass
per cell and assigns every cell the shipped `capMassBound`.  Fifty-two of the
eighty grid cells measure a sliver mass of zero at 200² samples and the grazing
cells are the only non-trivial ones, so a *uniform* bound is the honest
certificate until the analytic `mass(c < ρ)` inequality — the task
`scripts/lobe-error/check_cap_mass.py` documents as open — lands.  The API here
is what per-cell tightening plugs into: only `CellMassCert.bound` changes.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Real

/-- Per-cell bad-set mass budget: `1.5e-4`, a tenth of the `3/2000` reserve. -/
def cellMassBudget : Rat := 3 / 20000

theorem cellMassBudget_le : (cellMassBudget : ℝ) ≤ 3 / 2000 / 10 := by
  norm_num [cellMassBudget]

/-- A certified cell of the sampling domain: its coordinates and a bound on the
bad-set mass it contributes. -/
structure CellMassCert where
  /-- GGX alpha (`roughness²`) at the cell centre. -/
  alpha : Rat
  /-- View cosine at the cell centre. -/
  mu : Rat
  /-- Relative IOR at the cell centre. -/
  eta : Rat
  /-- Upper bound on `∫_{Gᶜ} (1+u)·f`. -/
  bound : Rat
  /-- A mass bound is nonnegative. -/
  bound_nonneg : 0 ≤ bound
  /-- The cell bound fits the per-cell budget (a tenth of the `3/2000`
  reserves, i.e. `1.5e-4`). -/
  le_budget : bound ≤ cellMassBudget

/-- The budget of `sampling_budget_alpha015_certified`, generalised to a cell
bound `β ≤ cellMassBudget`. -/
theorem sampling_budget_cell {β : ℝ} (hβ : β ≤ (cellMassBudget : ℝ)) :
    ((2 : ℝ)⁻¹ ^ 24) * (1 + 0) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) * (1101 / 1000000 + β) ≤ 3 / 2000 := by
  have h1 : (0 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ 24 := by positivity
  have h2 : (cellMassBudget : ℝ) = 3 / 20000 := by norm_num [cellMassBudget]
  rw [h2] at hβ
  nlinarith [hβ, h1]

/-- Cell-indexed energy theorem: the same conclusion as
`sampling_energy_alpha015_certified`, but with the bad-set mass bounded by the
cell's own certificate rather than the global constant. -/
theorem sampling_energy_cell (c : CellMassCert)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f fh : Ω → ℝ} {G : Set Ω} {v : ℝ}
    (hG : MeasurableSet G)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hfh : Integrable fh μ)
    (hgood : ∀ x ∈ G, |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hbad : ∀ x ∉ G, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * f x)
    (hmass : ∫ x in Gᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) * f x ∂μ ≤ (c.bound : ℝ))
    (hE : ∫ x, f x ∂μ ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂μ) v) :
    v ≤ 1 := by
  have hβ0 : (0 : ℝ) ≤ (c.bound : ℝ) := by exact_mod_cast c.bound_nonneg
  exact sampling_energy_of_split_bound μ hG (by norm_num) (by norm_num) hβ0
    hf0 hf hfh hgood hbad hmass hE (by norm_num) (by norm_num) hv
    (sampling_budget_cell (by exact_mod_cast c.le_budget))

/-- A cell certificate at the shipped constant. -/
def shippedCell (alpha mu eta : Rat) : CellMassCert :=
  { alpha := alpha, mu := mu, eta := eta, bound := 1 / 100000,
    bound_nonneg := by norm_num, le_budget := by norm_num [cellMassBudget] }

/-- The boundary grid, as cells carrying the shipped bound. -/
def boundaryCells : List CellMassCert :=
  [ shippedCell (3/20) (1/16) (2/3), shippedCell (3/20) (1/8) (2/3),
    shippedCell (3/20) (1/4) (2/3), shippedCell (3/20) (1/2) (2/3),
    shippedCell (3/20) 1 (2/3),
    shippedCell (3/20) (1/16) (3/2), shippedCell (3/20) (1/8) (3/2),
    shippedCell (3/20) (1/4) (3/2), shippedCell (3/20) (1/2) (3/2),
    shippedCell (3/20) 1 (3/2),
    shippedCell (3/20) (1/16) (5/8), shippedCell (3/20) (1/8) (5/8),
    shippedCell (3/20) (1/4) (5/8), shippedCell (3/20) (1/2) (5/8),
    shippedCell (3/20) 1 (5/8),
    shippedCell (3/20) (1/16) (8/5), shippedCell (3/20) (1/8) (8/5),
    shippedCell (3/20) (1/4) (8/5), shippedCell (3/20) (1/2) (8/5),
    shippedCell (3/20) 1 (8/5) ]

/-- Every cell in the shipped table satisfies its own budget. -/
theorem boundaryCells_budget :
    ∀ c ∈ boundaryCells, c.bound ≤ capMassBound := by
  intro c hc
  simp only [boundaryCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact le_rfl

end MtlxSpec.LobeError
