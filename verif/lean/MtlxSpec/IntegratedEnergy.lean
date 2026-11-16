import MtlxSpec.Energy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrated layer budgets

SPEC: MaterialX.PBRSpec.md L1111-1165
The measure is the cosine-weighted incident hemisphere measure. Each invocation
fixes an outgoing direction and a color channel. These results concern integrated
BRDF energy, rather than the pointwise fraction budget.
-/
namespace MtlxSpec
open MeasureTheory

noncomputable def directionalEnergy {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (f : S → ℝ) : ℝ := ∫ x, f x ∂μ

theorem integrated_mix {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f g : S → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (w : ℝ) :
    directionalEnergy μ (fun x => (1-w)*f x+w*g x) =
      (1-w)*directionalEnergy μ f+w*directionalEnergy μ g := by
  unfold directionalEnergy
  rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul,
    integral_const_mul]

theorem integrated_mix_le_one {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f g : S → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hfe : directionalEnergy μ f ≤ 1) (hge : directionalEnergy μ g ≤ 1) :
    directionalEnergy μ (fun x => (1-w)*f x+w*g x) ≤ 1 := by
  rw [integrated_mix μ f g hf hg]
  have h1 := mul_le_mul_of_nonneg_left hfe (sub_nonneg.mpr hw1)
  have h2 := mul_le_mul_of_nonneg_left hge hw0
  nlinarith

theorem integrated_layer_le_one {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (top base attenuation : S → ℝ) (ht : Integrable top μ)
    (hb : Integrable base μ) (ha : Integrable (fun x => attenuation x * base x) μ)
    (hb0 : ∀ x, 0 ≤ base x)
    (he1 : directionalEnergy μ top ≤ 1) (hbe : directionalEnergy μ base ≤ 1)
    (hat : ∀ x, attenuation x ≤ 1-directionalEnergy μ top) :
    directionalEnergy μ (fun x => top x + attenuation x * base x) ≤ 1 := by
  have hm : (∫ x, attenuation x * base x ∂μ) ≤
      (1-directionalEnergy μ top)*directionalEnergy μ base := by
    unfold directionalEnergy
    rw [← integral_const_mul]
    exact integral_mono ha (hb.const_mul _) (fun x => mul_le_mul_of_nonneg_right (hat x) (hb0 x))
  unfold directionalEnergy
  rw [integral_add ht ha]
  have h := mul_le_mul_of_nonneg_left hbe (sub_nonneg.mpr he1)
  unfold directionalEnergy at h hm
  nlinarith

/-- Two individually bounded lobes can violate energy when simply added. -/
theorem unattenuated_unit_lobes_exceed_budget :
    hemisphericalAlbedo (fun _ => 1 / Real.pi + 1 / Real.pi) > 1 := by
  have h : (fun _ : ℝ => 1 / Real.pi + 1 / Real.pi) =
      (fun _ : ℝ => 2 / Real.pi) := by funext x; ring
  rw [h, lambert_hemispherical_albedo]
  norm_num

/-- An integrable, nonnegative response kernel with directional albedo at most one.
`μ` must represent projected solid angle in the selected coordinates. -/
structure EnergyLobe {S : Type*} [MeasurableSpace S] (μ : Measure S) where
  response : S → ℝ
  integrable : Integrable response μ
  nonneg : ∀ x, 0 ≤ response x
  budget : directionalEnergy μ response ≤ 1

namespace EnergyLobe
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

noncomputable def energy (l : EnergyLobe μ) : ℝ := directionalEnergy μ l.response

theorem energy_nonneg (l : EnergyLobe μ) : 0 ≤ l.energy :=
  integral_nonneg l.nonneg

theorem energy_le_one (l : EnergyLobe μ) : l.energy ≤ 1 := l.budget

noncomputable def zero : EnergyLobe μ where
  response := fun _ => 0
  integrable := integrable_zero _ _ _
  nonneg := fun _ => le_rfl
  budget := by simp [directionalEnergy]

noncomputable def mix (a b : EnergyLobe μ) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    EnergyLobe μ where
  response := fun x => (1-w)*a.response x+w*b.response x
  integrable := (a.integrable.const_mul _).add (b.integrable.const_mul _)
  nonneg := fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (a.nonneg x))
    (mul_nonneg hw0 (b.nonneg x))
  budget := integrated_mix_le_one μ _ _ a.integrable b.integrable w hw0 hw1 a.budget b.budget

/-- Layer with an outgoing-direction-only throughput in the remaining energy budget. -/
noncomputable def layer (top base : EnergyLobe μ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1-top.energy) : EnergyLobe μ where
  response := fun x => top.response x+t*base.response x
  integrable := top.integrable.add (base.integrable.const_mul t)
  nonneg := fun x => add_nonneg (top.nonneg x) (mul_nonneg ht0 (base.nonneg x))
  budget := integrated_layer_le_one μ _ _ _ top.integrable base.integrable
    (base.integrable.const_mul t) base.nonneg top.budget base.budget (fun _ => ht1)

/-- Ideal energy-complement attenuation; this is not a native renderer policy claim. -/
noncomputable def budgetLayer (top base : EnergyLobe μ) : EnergyLobe μ :=
  layer top base (1-top.energy) (sub_nonneg.mpr top.budget) le_rfl

theorem layer_energy (top base : EnergyLobe μ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1-top.energy) :
    (layer top base t ht0 ht1).energy = top.energy+t*base.energy := by
  unfold energy directionalEnergy layer
  rw [integral_add top.integrable (base.integrable.const_mul _), integral_const_mul]

theorem budgetLayer_energy (top base : EnergyLobe μ) :
    (budgetLayer top base).energy = top.energy+(1-top.energy)*base.energy :=
  layer_energy _ _ _ _ _

noncomputable def stack (layers : List (EnergyLobe μ)) (base : EnergyLobe μ) : EnergyLobe μ :=
  layers.foldr budgetLayer base

theorem stack_energy_bounds (layers : List (EnergyLobe μ)) (base : EnergyLobe μ) :
    0 ≤ (stack layers base).energy ∧ (stack layers base).energy ≤ 1 :=
  ⟨energy_nonneg _, energy_le_one _⟩

theorem mix_zero (a b : EnergyLobe μ) : (mix a b 0 le_rfl (by norm_num)).response = a.response := by
  funext x; simp [mix]

theorem mix_one (a b : EnergyLobe μ) : (mix a b 1 (by norm_num) le_rfl).response = b.response := by
  funext x; simp [mix]

theorem transparent_layer (base : EnergyLobe μ) :
    (budgetLayer zero base).response = base.response := by
  funext x; simp [budgetLayer, layer, energy, directionalEnergy, zero]

theorem layer_over_unit (top base : EnergyLobe μ) (hb : base.energy = 1) :
    (budgetLayer top base).energy = 1 := by rw [budgetLayer_energy, hb]; ring

theorem layer_over_zero (top base : EnergyLobe μ) (hb : base.energy = 0) :
    (budgetLayer top base).energy = top.energy := by rw [budgetLayer_energy, hb]; ring

end EnergyLobe
end MtlxSpec
