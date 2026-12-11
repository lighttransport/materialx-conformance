import MtlxSpec.IntegratedEnergy

/-!
# Operations on energy lobes

SPEC: MaterialX.PBRSpec.md L1111-1165
Scaling a lobe by a factor in [0,1], and moving lobes that live on different sample spaces onto
one disjoint-union space, so that lobes parameterized differently (a polar angle, a sampler's
unit square) can be mixed and layered together. Energies are unchanged.
-/
namespace MtlxSpec
open MeasureTheory

namespace EnergyLobe
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S}

/-- A lobe scaled by a factor in [0,1] (a tint or a weight). -/
noncomputable def scale (l : EnergyLobe μ) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : EnergyLobe μ where
  response := fun x => k * l.response x
  integrable := l.integrable.const_mul k
  nonneg := fun x => mul_nonneg hk0 (l.nonneg x)
  budget := by
    unfold directionalEnergy
    rw [integral_const_mul]
    have h := l.budget
    have h0 := l.energy_nonneg
    unfold energy directionalEnergy at h0
    unfold directionalEnergy at h
    nlinarith

theorem scale_energy (l : EnergyLobe μ) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    (l.scale k hk0 hk1).energy = k * l.energy := by
  unfold energy directionalEnergy scale
  exact integral_const_mul _ _

/-- The disjoint union of two sample spaces, each with its own measure. -/
noncomputable def sumMeasure (μ : Measure S) (ν : Measure T) : Measure (S ⊕ T) :=
  μ.map Sum.inl + ν.map Sum.inr

theorem measurableEmbedding_inl : MeasurableEmbedding (Sum.inl : S → S ⊕ T) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩

theorem measurableEmbedding_inr : MeasurableEmbedding (Sum.inr : T → S ⊕ T) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩

theorem sumMeasure_integrable (μ : Measure S) (ν : Measure T) (f : S ⊕ T → ℝ)
    (hl : Integrable (fun x => f (Sum.inl x)) μ) (hr : Integrable (fun y => f (Sum.inr y)) ν) :
    Integrable f (sumMeasure μ ν) :=
  Integrable.add_measure
    ((MeasurableEmbedding.integrable_map_iff measurableEmbedding_inl).mpr hl)
    ((MeasurableEmbedding.integrable_map_iff measurableEmbedding_inr).mpr hr)

theorem sumMeasure_integral (μ : Measure S) (ν : Measure T) (f : S ⊕ T → ℝ)
    (hl : Integrable (fun x => f (Sum.inl x)) μ) (hr : Integrable (fun y => f (Sum.inr y)) ν) :
    (∫ z, f z ∂sumMeasure μ ν) = (∫ x, f (Sum.inl x) ∂μ) + ∫ y, f (Sum.inr y) ∂ν := by
  unfold sumMeasure
  rw [integral_add_measure ((MeasurableEmbedding.integrable_map_iff measurableEmbedding_inl).mpr hl)
    ((MeasurableEmbedding.integrable_map_iff measurableEmbedding_inr).mpr hr),
    MeasurableEmbedding.integral_map measurableEmbedding_inl, MeasurableEmbedding.integral_map measurableEmbedding_inr]

/-- A lobe on the left space, as a lobe on the union (zero on the right). -/
noncomputable def inl (l : EnergyLobe μ) (ν : Measure T) : EnergyLobe (sumMeasure μ ν) where
  response := Sum.elim l.response (fun _ => 0)
  integrable := sumMeasure_integrable μ ν _ (by simpa using l.integrable) (by simp)
  nonneg := by rintro (x | y) <;> simp [l.nonneg]
  budget := by
    unfold directionalEnergy
    rw [sumMeasure_integral μ ν _ (by simpa using l.integrable) (by simp)]
    simpa [directionalEnergy] using l.budget

/-- A lobe on the right space, as a lobe on the union (zero on the left). -/
noncomputable def inr {ν : Measure T} (l : EnergyLobe ν) (μ : Measure S) :
    EnergyLobe (sumMeasure μ ν) where
  response := Sum.elim (fun _ => 0) l.response
  integrable := sumMeasure_integrable μ ν _ (by simp) (by simpa using l.integrable)
  nonneg := by rintro (x | y) <;> simp [l.nonneg]
  budget := by
    unfold directionalEnergy
    rw [sumMeasure_integral μ ν _ (by simp) (by simpa using l.integrable)]
    simpa [directionalEnergy] using l.budget

theorem inl_energy (l : EnergyLobe μ) (ν : Measure T) : (l.inl ν).energy = l.energy := by
  unfold energy directionalEnergy
  rw [show (l.inl ν).response = Sum.elim l.response (fun _ => 0) from rfl,
    sumMeasure_integral μ ν _ (by simpa using l.integrable) (by simp)]
  simp

theorem inr_energy {ν : Measure T} (l : EnergyLobe ν) (μ : Measure S) :
    (l.inr μ).energy = l.energy := by
  unfold energy directionalEnergy
  rw [show (l.inr μ).response = Sum.elim (fun _ => 0) l.response from rfl,
    sumMeasure_integral μ ν _ (by simp) (by simpa using l.integrable)]
  simp

/-- Layer with the throughput `max 0 (1 - upper)`, where `upper` is any upper bound of the top
lobe's energy: the form an implementation uses when it has a closed-form bound and not the
exact albedo. Energy is lost when the bound is not tight, never gained. -/
noncomputable def boundLayer (top base : EnergyLobe μ) (upper : ℝ) (hu : top.energy ≤ upper) :
    EnergyLobe μ :=
  layer top base (max 0 (1 - upper)) (le_max_left _ _)
    (max_le (sub_nonneg.mpr top.budget) (by linarith))

end EnergyLobe
end MtlxSpec
