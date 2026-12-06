import Mathlib
import MtlxSpec.Extension.CapMassRegionAll
import MtlxSpec.Extension.CapMassEnergy
import MtlxSpec.Extension.VndfSampler

/-!
EXT-SUPPORT: EXT-001 — the energy theorem on a parameter *region*.

`sampling_energy_region`: for every region cell `c ∈ regionCells` and *every* real `(α, μ)` in it
(not just the grid node), the certified energy theorem holds for the VNDF sampler on the unit
square, with the good set `{incidence cosine ≥ ρ}` of that `(α, μ)`.  The unweighted bad mass comes
from the kernel-checked `capMassRegionGrid` (relative half-width `2^-16` around each of the 20 nodes).

No `sorry`, no project axiom, no `native_decide`.
-/
universe u

namespace MtlxSpec.LobeError

open MeasureTheory Set Binary32

/-- Good set at real parameters `(α, μ)`. -/
def goodSetOfR {Ω : Type u} (α μ : ℝ) (Y : Ω → ℝ × ℝ) : Set Ω :=
  {ω | ¬ BadAt α μ ((1 / 1000 : ℚ) : ℝ) (svOf μ) (sxOf α μ) (szOf α μ) (Y ω).1 (Y ω).2}

theorem goodSetOfR_measurable {Ω : Type u} [MeasurableSpace Ω] (α μ : ℝ) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y) : MeasurableSet (goodSetOfR α μ Y) := by
  have h1 : Measurable fun ω => (Y ω).1 := hY.fst
  have h2 : Measurable fun ω => (Y ω).2 := hY.snd
  have hN : Measurable fun ω => Nf α μ (svOf μ) (sxOf α μ) (szOf α μ) (Y ω).1 (Y ω).2 := by
    unfold Nf radial; fun_prop
  have hS : Measurable fun ω => ((1 / 1000 : ℚ) : ℝ) *
      √(Sf α (sxOf α μ) (szOf α μ) (Y ω).1 (Y ω).2) := by
    unfold Sf radial; fun_prop
  exact (measurableSet_lt hN hS).compl

theorem compl_goodSetOfR {Ω : Type u} (α μ : ℝ) (Y : Ω → ℝ × ℝ) :
    (goodSetOfR α μ Y)ᶜ = {ω | BadAt α μ ((1 / 1000 : ℚ) : ℝ) (svOf μ) (sxOf α μ) (szOf α μ)
      (Y ω).1 (Y ω).2} := by
  ext ω; simp [goodSetOfR]

theorem region_bad_mass_le {Ω : Type u} [MeasurableSpace Ω] (m : Measure Ω)
    (c : ℚ × ℚ × ℚ × ℚ) (hc : c ∈ regionCells) {Y : Ω → ℝ × ℝ} (hY : Measurable Y)
    (hlaw : m.map Y = ENNReal.ofReal (1 / Real.pi) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi))
    (α μ : ℝ) (h1 : (c.1 : ℝ) ≤ α) (h2 : α ≤ c.2.1) (h3 : (c.2.2.1 : ℝ) ≤ μ) (h4 : μ ≤ c.2.2.2) :
    (m (goodSetOfR α μ Y)ᶜ).toReal ≤ (capMassUnweighted : ℝ) := by
  rw [compl_goodSetOfR]
  have h := capMassRegionGrid c hc m hY hlaw α μ h1 h2 h3 h4
  refine le_trans h ?_
  have : cellMassBudget ≤ capMassUnweighted := by norm_num [cellMassBudget, capMassUnweighted]
  exact_mod_cast this

theorem sampling_energy_region
    (c : ℚ × ℚ × ℚ × ℚ) (hc : c ∈ regionCells) (α μ : ℝ)
    (h1 : (c.1 : ℝ) ≤ α) (h2 : α ≤ c.2.1) (h3 : (c.2.2.1 : ℝ) ≤ μ) (h4 : μ ≤ c.2.2.2)
    {f fh : ℝ × ℝ → ℝ} {v : ℝ}
    (a2 vb lb : ℝ × ℝ → Bits) {F Fh : ℝ × ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f unitSquare) (hfh : Integrable fh unitSquare)
    (hrange : ∀ x ∈ goodSetOfR α μ vndfY, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ goodSetOfR α μ vndfY, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ goodSetOfR α μ vndfY, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ goodSetOfR α μ vndfY,
      f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hE : ∫ x, f x ∂unitSquare ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂unitSquare) v) :
    v ≤ 1 :=
  sampling_energy_wide_bits_abs unitSquare a2 vb lb (G := goodSetOfR α μ vndfY)
    (goodSetOfR_measurable α μ vndfY_measurable) hf0 hf1 hfh0 hfh1 hf hfh hrange hF hW hfeq
    (region_bad_mass_le unitSquare c hc vndfY_measurable vndfY_law α μ h1 h2 h3 h4) hE hv

end MtlxSpec.LobeError
