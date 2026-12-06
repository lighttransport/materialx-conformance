import MtlxSpec.IntegratedEnergy
import MtlxSpec.OpenPBRResponse

/-!
# Integrated OpenPBR layer contracts
SPEC: MaterialX.PBRSpec.md L1111-1165, L1972-2150
Weights and transmittances are fixed for the outgoing direction and do not vary
with the incident integration variable. Every channel has an integrable,
nonnegative response and shares its energy budget with its transmittance.
Unlike `BsdfFractionBudget`, this contract does not bound a BRDF pointwise by one.
-/
namespace MtlxSpec
open MeasureTheory

structure IntegratedBsdfBudget {S : Type} [MeasurableSpace S]
    (μ : Measure S) (b : Bsdf S) : Prop where
  integrable : ∀ i, Integrable (fun q => b.response q i) μ
  response_nonneg : ∀ q i, 0 ≤ b.response q i
  throughput : ∃ t : Fin 3 → ℝ, (∀ q i, b.transmittance q i = t i) ∧
    ∀ i, 0 ≤ t i ∧ directionalEnergy μ (fun q => b.response q i) + t i ≤ 1

namespace IntegratedBsdfBudget
variable {S : Type} [MeasurableSpace S] {μ : Measure S}

theorem energy_nonneg {b : Bsdf S} (h : IntegratedBsdfBudget μ b) (i : Fin 3) :
    0 ≤ directionalEnergy μ (fun q => b.response q i) := integral_nonneg (fun q => h.response_nonneg q i)

theorem energy_le_one {b : Bsdf S} (h : IntegratedBsdfBudget μ b) (i : Fin 3) :
    directionalEnergy μ (fun q => b.response q i) ≤ 1 := by
  obtain ⟨t, _, ht⟩ := h.throughput
  linarith [(ht i).1, (ht i).2]

theorem transparent : IntegratedBsdfBudget μ (transparentBsdf S) := by
  refine ⟨fun _ => integrable_zero _ _ _, fun _ _ => le_rfl, ?_⟩
  refine ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
  intro i
  simp [directionalEnergy, transparentBsdf]

theorem mix {a b : Bsdf S} (ha : IntegratedBsdfBudget μ a) (hb : IntegratedBsdfBudget μ b)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IntegratedBsdfBudget μ (mixBsdf a b (fun _ => w)) := by
  obtain ⟨ta, hta, hat⟩ := ha.throughput
  obtain ⟨tb, htb, hbt⟩ := hb.throughput
  refine ⟨fun i => ((ha.integrable i).const_mul _).add ((hb.integrable i).const_mul _), ?_, ?_⟩
  · intro q i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (ha.response_nonneg q i))
      (mul_nonneg hw0 (hb.response_nonneg q i))
  · refine ⟨fun i => (1-w)*ta i+w*tb i, ?_, ?_⟩
    · intro q i; simp [mixBsdf, spectrumAdd, spectrumScale, hta, htb]
    · intro i
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (hat i).1)
        (mul_nonneg hw0 (hbt i).1), ?_⟩
      change directionalEnergy μ (fun q => (1-w)*a.response q i+w*b.response q i) + _ ≤ 1
      rw [integrated_mix μ _ _ (ha.integrable i) (hb.integrable i)]
      have h1 := mul_le_mul_of_nonneg_left (hat i).2 (sub_nonneg.mpr hw1)
      have h2 := mul_le_mul_of_nonneg_left (hbt i).2 hw0
      nlinarith

theorem layer {top base : Bsdf S} (ht : IntegratedBsdfBudget μ top)
    (hb : IntegratedBsdfBudget μ base) : IntegratedBsdfBudget μ (layerBsdf top base) := by
  obtain ⟨t, hte, htb⟩ := ht.throughput
  obtain ⟨b, hbe, hbb⟩ := hb.throughput
  have heq : ∀ i, (fun q => (layerBsdf top base).response q i) =
      fun q => top.response q i+t i*base.response q i := by
    intro i; funext q; simp [layerBsdf, spectrumAdd, spectrumMul, hte]
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [heq]; exact (ht.integrable i).add ((hb.integrable i).const_mul _)
  · intro q i
    change 0 ≤ top.response q i+top.transmittance q i*base.response q i
    rw [hte]
    exact add_nonneg (ht.response_nonneg q i) (mul_nonneg (htb i).1 (hb.response_nonneg q i))
  · refine ⟨fun i => t i*b i, ?_, ?_⟩
    · intro q i; simp [layerBsdf, spectrumMul, hte, hbe]
    · intro i
      refine ⟨mul_nonneg (htb i).1 (hbb i).1, ?_⟩
      rw [heq]
      unfold directionalEnergy
      rw [integral_add (ht.integrable i) ((hb.integrable i).const_mul _), integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left (hbb i).2 (htb i).1
      unfold directionalEnergy at hm
      have hh := (htb i).2
      unfold directionalEnergy at hh
      nlinarith

end IntegratedBsdfBudget

/-- Lift physical lobes to the graph's RGB response/transmittance interface.
The throughput is the exact remaining directional budget, constant in incident direction. -/
noncomputable def energyLobesBsdf {S : Type} [MeasurableSpace S] {μ : Measure S}
    (l : Fin 3 → EnergyLobe μ) : Bsdf S where
  response := fun q i => (l i).response q
  transmittance := fun _ i => 1-(l i).energy

theorem energyLobesBsdf_budget {S : Type} [MeasurableSpace S] {μ : Measure S}
    (l : Fin 3 → EnergyLobe μ) : IntegratedBsdfBudget μ (energyLobesBsdf l) := by
  refine ⟨fun i => (l i).integrable, fun q i => (l i).nonneg q, ?_⟩
  refine ⟨fun i => 1-(l i).energy, fun _ _ => rfl, ?_⟩
  intro i
  exact ⟨sub_nonneg.mpr (l i).budget, by unfold EnergyLobe.energy; dsimp [energyLobesBsdf]; linarith⟩

/-- Integrated energy contract for the actual OpenPBR mix/layer expression.
Each invocation fixes the outgoing direction; all five weights are incident-independent. -/
theorem openPbrSurface_integratedBudget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (L : OpenPbrLobes S) (sub tr metal sheen coat : ℝ)
    (hsub : 0 ≤ sub ∧ sub ≤ 1) (htr : 0 ≤ tr ∧ tr ≤ 1)
    (hmetal : 0 ≤ metal ∧ metal ≤ 1) (hsheen : 0 ≤ sheen ∧ sheen ≤ 1)
    (hcoat : 0 ≤ coat ∧ coat ≤ 1)
    (hd : IntegratedBsdfBudget μ L.diffuse) (hss : IntegratedBsdfBudget μ L.subsurface)
    (ht : IntegratedBsdfBudget μ L.translucent) (hsp : IntegratedBsdfBudget μ L.specularDielectric)
    (hm : IntegratedBsdfBudget μ L.metalSpecular) (hsh : IntegratedBsdfBudget μ L.sheen)
    (hc : IntegratedBsdfBudget μ L.coat) :
    IntegratedBsdfBudget μ (openPbrSurface L
      ⟨fun _ => sub, fun _ => tr, fun _ => metal, fun _ => sheen, fun _ => coat⟩) := by
  exact IntegratedBsdfBudget.layer
    (IntegratedBsdfBudget.mix IntegratedBsdfBudget.transparent hc coat hcoat.1 hcoat.2)
    (IntegratedBsdfBudget.layer
      (IntegratedBsdfBudget.mix IntegratedBsdfBudget.transparent hsh sheen hsheen.1 hsheen.2)
      (IntegratedBsdfBudget.mix
        (IntegratedBsdfBudget.layer hsp
          (IntegratedBsdfBudget.mix
            (IntegratedBsdfBudget.mix hd hss sub hsub.1 hsub.2) ht tr htr.1 htr.2))
        hm metal hmetal.1 hmetal.2))


/-- SPEC: MaterialX.PBRSpec.md L1972-2150.
Opaque specialization: no transmission or sheen; certified specular, metal and coat
lobes share an incident-direction-independent budget with their substrates. -/
noncomputable def opaqueEnergySurface {S : Type} [MeasurableSpace S] {μ : Measure S}
    (diffuse specular metal coat : Fin 3 → EnergyLobe μ) (m c : ℝ) : Bsdf S :=
  openPbrSurface
    ⟨energyLobesBsdf diffuse, transparentBsdf S, transparentBsdf S,
      energyLobesBsdf specular, energyLobesBsdf metal, transparentBsdf S,
      energyLobesBsdf coat⟩
    ⟨fun _ => 0, fun _ => 0, fun _ => m, fun _ => 0, fun _ => c⟩

theorem opaqueEnergySurface_budget {S : Type} [MeasurableSpace S] {μ : Measure S}
    (diffuse specular metal coat : Fin 3 → EnergyLobe μ) (m c : ℝ)
    (hm : 0 ≤ m ∧ m ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    IntegratedBsdfBudget μ (opaqueEnergySurface diffuse specular metal coat m c) :=
  openPbrSurface_integratedBudget μ _ 0 0 m 0 c
    ⟨le_rfl,by norm_num⟩ ⟨le_rfl,by norm_num⟩ hm ⟨le_rfl,by norm_num⟩ hc
    (energyLobesBsdf_budget diffuse) IntegratedBsdfBudget.transparent
    IntegratedBsdfBudget.transparent (energyLobesBsdf_budget specular)
    (energyLobesBsdf_budget metal) IntegratedBsdfBudget.transparent (energyLobesBsdf_budget coat)


/-- The graph's finite layer-stack operator preserves integrated budgets. -/
theorem integrated_layer_stack {S : Type} [MeasurableSpace S] {μ : Measure S}
    (layers : List (Bsdf S)) (h : ∀ b ∈ layers, IntegratedBsdfBudget μ b) :
    IntegratedBsdfBudget μ (layerBsdfStack layers) := by
  induction layers with
  | nil => exact IntegratedBsdfBudget.transparent
  | cons top rest ih =>
    exact IntegratedBsdfBudget.layer (h top (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem opaqueEnergySurface_full_metal_no_coat {S : Type} [MeasurableSpace S] {μ : Measure S}
    (diffuse specular metal coat : Fin 3 → EnergyLobe μ) :
    opaqueEnergySurface diffuse specular metal coat 1 0 = energyLobesBsdf metal := by
  ext q i <;> simp [opaqueEnergySurface, openPbrSurface, openPbrOpaqueBase,
    weightedLobe, mixBsdf, layerBsdf, transparentBsdf, spectrumAdd, spectrumScale, spectrumMul]

theorem opaqueEnergySurface_dielectric_no_coat {S : Type} [MeasurableSpace S] {μ : Measure S}
    (diffuse specular metal coat : Fin 3 → EnergyLobe μ) :
    opaqueEnergySurface diffuse specular metal coat 0 0 =
      layerBsdf (energyLobesBsdf specular) (energyLobesBsdf diffuse) := by
  ext q i <;> simp [opaqueEnergySurface, openPbrSurface, openPbrOpaqueBase,
    openPbrDielectric, openPbrDielectricBase,
    weightedLobe, mixBsdf, layerBsdf, transparentBsdf, spectrumAdd, spectrumScale, spectrumMul]

end MtlxSpec
