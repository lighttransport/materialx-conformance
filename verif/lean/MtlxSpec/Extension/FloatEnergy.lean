import Mathlib
import MtlxSpec.Extension.FloatTree
import MtlxSpec.Extension.PointwiseEnergyInstance
import MtlxSpec.Extension.CapMassCells

/-!
EXT-SUPPORT: EXT-001 — the energy theorem on the binary32 grid sampler.

`sampling_energy_float`: for a float cell `D` whose float-bad grid mass is at most
`cellMassBudget`, the certified energy theorem holds on `Ω = Fin N × Fin N` with the uniform grid
measure, with `G` = the samples whose binary32 half-vector has incidence cosine `≥ ρ` (and lie in
the bulk rows).  The unweighted bad mass hypothesis `hm` is *derived* from the cell bound.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Binary32

theorem sampling_energy_float (D : FloatCellData)
    (hbound : (gridMeasure {p | ¬ floatGood D p}).toReal ≤ (cellMassBudget : ℝ))
    {f fh : GridΩ → ℝ} {v : ℝ}
    (a2 vb lb : GridΩ → Bits) {F Fh : GridΩ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f gridMeasure) (hfh : Integrable fh gridMeasure)
    (hrange : ∀ x ∈ {p | floatGood D p}, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ {p | floatGood D p}, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ {p | floatGood D p}, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ {p | floatGood D p},
      f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hE : ∫ x, f x ∂gridMeasure ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂gridMeasure) v) :
    v ≤ 1 := by
  have hm : (gridMeasure ({p | floatGood D p})ᶜ).toReal ≤ (capMassUnweighted : ℝ) := by
    have : ({p | floatGood D p})ᶜ = {p | ¬ floatGood D p} := by ext p; simp
    rw [this]
    refine hbound.trans ?_
    have : cellMassBudget ≤ capMassUnweighted := by norm_num [cellMassBudget, capMassUnweighted]
    exact_mod_cast this
  exact sampling_energy_wide_bits_abs gridMeasure a2 vb lb (G := {p | floatGood D p})
    (MeasurableSet.of_discrete) hf0 hf1 hfh0 hfh1 hf hfh hrange hF hW hfeq hm hE hv

end MtlxSpec.LobeError
