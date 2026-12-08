import MtlxSpec.OpenPBRFuzz

/-!
# OpenPBR dielectric transmission and the double Fresnel factor
SPEC: MaterialX.PBRSpec.md L1972-2150
The OpenPBR graph builds the glass interface as
`layer(dielectric_bsdf(R), mix(dielectric_bsdf(T), opaque_base))`. The R top is an
albedo-scaled closure (response `r`, throughput `1 - E_R`); the T lobe is the microfacet BTDF,
whose kernel `k` already carries `1 - F` per microfacet and transmits nothing further.

`dielectricTransmissionBsdf_budget` discharges the `translucent` contract of
`openPbrSurface_integratedBudget` for any BTDF kernel with `∫ k ≤ 1`, and
`openPbrGlass_budget` closes the glass layer. `openPbrGlass_transmitted_energy` computes the
transmitted energy `(1 - E_R) ∫ k` exactly, and `openPbrGlass_double_fresnel_loss` shows it is
strictly below the single-interface value `∫ k` whenever the top reflects anything
(issues/materialx/02). `smoothInterface_double_fresnel_energy` evaluates the smooth case:
`F + (1-F)²` instead of `F + (1-F) = 1`, a loss of `F (1-F)`, about 5% at `F = 53/1000`.
-/
namespace MtlxSpec
open MeasureTheory

/-- SPEC: MaterialX.PBRSpec.md L1972-2150.
`dielectric_bsdf` in T mode: a BTDF kernel `k` tinted per channel; nothing is transmitted to a
further base. -/
noncomputable def dielectricTransmissionBsdf {S : Type} (k : S → ℝ) (tint : Fin 3 → ℝ) :
    Bsdf S where
  response := fun q i => tint i * k q
  transmittance := fun _ _ => 0

theorem dielectricTransmissionBsdf_eq {S : Type} (k : S → ℝ) (tint : Fin 3 → ℝ) :
    dielectricTransmissionBsdf k tint = albedoScaledSheenBsdf k tint 1 := by
  ext q i <;> simp [dielectricTransmissionBsdf, albedoScaledSheenBsdf]

theorem dielectricTransmissionBsdf_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (k : S → ℝ) (tint : Fin 3 → ℝ) (hk : Integrable k μ) (hk0 : ∀ q, 0 ≤ k q)
    (hkE : directionalEnergy μ k ≤ 1) (ht : ∀ i, 0 ≤ tint i ∧ tint i ≤ 1) :
    IntegratedBsdfBudget μ (dielectricTransmissionBsdf k tint) := by
  rw [dielectricTransmissionBsdf_eq]
  exact albedoScaledSheen_budget μ k tint 1 hk hk0 ht hkE le_rfl

/-- SPEC: MaterialX.PBRSpec.md L1972-2150.
The graph's glass interface: R top (response `r`, throughput `1 - E_R`) layered over the
T lobe. -/
noncomputable def openPbrGlass {S : Type} (r : S → ℝ) (ER : ℝ) (k : S → ℝ) : Bsdf S :=
  layerBsdf (albedoScaledSheenBsdf r (fun _ => 1) ER) (dielectricTransmissionBsdf k (fun _ => 1))

theorem openPbrGlass_budget {S : Type} [MeasurableSpace S] (μ : Measure S)
    (r k : S → ℝ) (ER : ℝ) (hr : Integrable r μ) (hr0 : ∀ q, 0 ≤ r q)
    (hcover : directionalEnergy μ r ≤ ER) (hER : ER ≤ 1)
    (hk : Integrable k μ) (hk0 : ∀ q, 0 ≤ k q) (hkE : directionalEnergy μ k ≤ 1) :
    IntegratedBsdfBudget μ (openPbrGlass r ER k) :=
  IntegratedBsdfBudget.layer
    (albedoScaledSheen_budget μ r _ ER hr hr0 (fun _ => ⟨zero_le_one, le_rfl⟩) hcover hER)
    (dielectricTransmissionBsdf_budget μ k _ hk hk0 hkE (fun _ => ⟨zero_le_one, le_rfl⟩))

/-- The transmitted part of the glass layer integrates to `(1 - E_R) ∫ k`. -/
theorem openPbrGlass_transmitted_energy {S : Type} [MeasurableSpace S] (μ : Measure S)
    (r k : S → ℝ) (ER : ℝ) (hr : Integrable r μ) (hk : Integrable k μ) (i : Fin 3) :
    directionalEnergy μ (fun q => (openPbrGlass r ER k).response q i) =
      directionalEnergy μ r + (1 - ER) * directionalEnergy μ k := by
  unfold directionalEnergy
  simp only [openPbrGlass, layerBsdf, albedoScaledSheenBsdf, dielectricTransmissionBsdf,
    spectrumAdd, spectrumMul, one_mul]
  rw [integral_add hr (hk.const_mul _), integral_const_mul]

/-- SPEC: MaterialX.PBRSpec.md L286, L1142.
SPEC-ISSUE: LEAN-702 — the OpenPBR glass layer applies the dielectric Fresnel twice.
Whenever the R top has positive albedo and the BTDF transmits anything, the graph transmits
strictly less than the single interface `∫ k` (issues/materialx/02). -/
theorem openPbrGlass_double_fresnel_loss {S : Type} [MeasurableSpace S] (μ : Measure S)
    (k : S → ℝ) (ER : ℝ) (hER : 0 < ER) (hk : 0 < directionalEnergy μ k) :
    (1 - ER) * directionalEnergy μ k < directionalEnergy μ k := by
  nlinarith

/-- Smooth interface at Fresnel reflectance `F`: R top albedo `F`, BTDF energy `1 - F`. The
graph conserves `F + (1-F)²`, short of `1` by exactly `F (1-F)`. -/
theorem smoothInterface_double_fresnel_energy (F : ℝ) :
    1 - (F + (1 - F) * (1 - F)) = F * (1 - F) := by ring

theorem smoothInterface_double_fresnel_lt_one {F : ℝ} (h0 : 0 < F) (h1 : F < 1) :
    F + (1 - F) * (1 - F) < 1 := by nlinarith

/-- Glass at IOR 1.6 has normal-incidence `F ≈ 53/1000`; the graph loses `50191/10⁶ ≈ 5%`. -/
theorem smoothInterface_double_fresnel_ior16 :
    (1 : ℚ) - (53/1000 + (1 - 53/1000) * (1 - 53/1000)) = 50191 / 1000000 := by norm_num

end MtlxSpec
