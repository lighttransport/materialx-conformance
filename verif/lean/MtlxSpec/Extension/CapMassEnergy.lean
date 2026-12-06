import Mathlib
import MtlxSpec.Extension.CapMassGridAll
import MtlxSpec.Extension.PointwiseEnergyInstance

/-!
EXT-SUPPORT: EXT-001 — the grid cap-mass certificate wired into the energy theorem.

`sampling_energy_grid` instantiates `sampling_energy_wide_bits_abs` with the good set
`G = {ω | incidence cosine ≥ ρ}` of a grid cell `(α, μ) ∈ gridCells`; its `hG` is proved
(measurability of the slice) and its `hm` (unweighted bad mass `≤ 1/5000`) comes from the
kernel-checked `capMassGrid`, so no cap-mass number is trusted any more for those cells.

Not covered (by design): points between grid nodes — the certificate is at the table's
nodes, as `boundaryCells`/`CellMassCert` already were.  The sampling map `Y = (u2, ψ)` and
its uniform law are hypotheses (`hY`, `hlaw`).

No `sorry`, no project axiom, no `native_decide`.
-/
universe u

namespace MtlxSpec.LobeError

open MeasureTheory Set Binary32

/-- The good set of a grid cell: incidence cosine at least `ρ = 1/1000`. -/
def goodSetOf {Ω : Type u} (α mu : ℚ) (Y : Ω → ℝ × ℝ) : Set Ω :=
  {ω | ¬ BadAt (α : ℝ) (mu : ℝ) ((1 / 1000 : ℚ) : ℝ) (svOf mu) (sxOf α mu) (szOf α mu)
    (Y ω).1 (Y ω).2}

theorem goodSetOf_measurable {Ω : Type u} [MeasurableSpace Ω] (α mu : ℚ) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y) : MeasurableSet (goodSetOf α mu Y) := by
  have h1 : Measurable fun ω => (Y ω).1 := hY.fst
  have h2 : Measurable fun ω => (Y ω).2 := hY.snd
  have hN : Measurable fun ω => Nf (α : ℝ) (mu : ℝ) (svOf mu) (sxOf α mu) (szOf α mu)
      (Y ω).1 (Y ω).2 := by
    unfold Nf radial; fun_prop
  have hS : Measurable fun ω => ((1 / 1000 : ℚ) : ℝ) *
      √(Sf (α : ℝ) (sxOf α mu) (szOf α mu) (Y ω).1 (Y ω).2) := by
    unfold Sf radial; fun_prop
  exact (measurableSet_lt hN hS).compl

theorem compl_goodSetOf {Ω : Type u} (α mu : ℚ) (Y : Ω → ℝ × ℝ) :
    (goodSetOf α mu Y)ᶜ = {ω | BadAt (α : ℝ) (mu : ℝ) ((1 / 1000 : ℚ) : ℝ) (svOf mu)
      (sxOf α mu) (szOf α mu) (Y ω).1 (Y ω).2} := by
  ext ω; simp [goodSetOf]

/-- The unweighted bad mass of a grid cell is at most `1/5000`, from the kernel-checked
tree certificates. -/
theorem grid_bad_mass_le {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) (α mu : ℚ)
    (hcell : (α, mu) ∈ gridCells) {Y : Ω → ℝ × ℝ} (hY : Measurable Y)
    (hlaw : m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)) :
    (m (goodSetOf α mu Y)ᶜ).toReal ≤ (capMassUnweighted : ℝ) := by
  rw [compl_goodSetOf]
  have h := capMassGrid (α, mu) hcell m hY hlaw
  refine le_trans h ?_
  have : cellMassBudget ≤ capMassUnweighted := by norm_num [cellMassBudget, capMassUnweighted]
  exact_mod_cast this

/-- The energy theorem for a grid cell: the sliver mass is certified in the kernel. -/
theorem sampling_energy_grid
    {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (α mu : ℚ) (hcell : (α, mu) ∈ gridCells)
    {Y : Ω → ℝ × ℝ} (hY : Measurable Y)
    (hlaw : m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi))
    {f fh : Ω → ℝ} {v : ℝ}
    (a2 vb lb : Ω → Bits) {F Fh : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f m) (hfh : Integrable fh m)
    (hrange : ∀ x ∈ goodSetOf α mu Y, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ goodSetOf α mu Y, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ goodSetOf α mu Y, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ goodSetOf α mu Y,
      f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hE : ∫ x, f x ∂m ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂m) v) :
    v ≤ 1 :=
  sampling_energy_wide_bits_abs m a2 vb lb (G := goodSetOf α mu Y)
    (goodSetOf_measurable α mu hY) hf0 hf1 hfh0 hfh1 hf hfh hrange hF hW hfeq
    (grid_bad_mass_le m α mu hcell hY hlaw) hE hv

end MtlxSpec.LobeError
