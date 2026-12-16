import MtlxSpec.Extension.LightBsdfSurface
import MtlxSpec.AlbedoRocqTable

/-! EXT-SUPPORT: EXT-003 — optional thick-glass compensation. Use the clear
interface for the budget so compensation never cancels absorption.

SUPERSEDED as the renderer's method: the renderer now compensates thick glass with the random
walk of `LightBsdfWalk.lean`, not this table gain. The theorems stay valid; they cost about 7 s of
the gate and `LightBsdfLookupBox` and `LightBsdfPrepare` build on them. -/
namespace MtlxSpec.LightBsdf
open Real MeasureTheory Transport Certified AlbedoTableLookup
noncomputable section

theorem tintedGlass_le_clear (θ a η : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (c d s : ℝ) :
    (tintedGlass θ a η he ht ht1 c d s).energy ≤ visibleNormalAlbedo (cos θ) a η := by
  have hm : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  rw [← glass_energy _ _ _ hm ha he]
  apply integral_mono_ae (tintedGlass θ a η he ht ht1 c d s).integrable
    (glassLobe _ _ _ hm he).integrable
  filter_upwards [capBand_ae] with q hq
  let v := albedoView (cos θ)
  let h := anisotropicCapHalf a a v q.1 q.2
  have hc : 0 ≤ dot v h := anisotropicCapHalf_incidence_nonneg a a v hm _ _ hq.1 hq.2
  have hT : 0 ≤ visibleTransmissionHalfPower a η v h :=
    mul_nonneg (sub_nonneg.mpr (nativeDielectricPowerFresnel_range _ _ he hc).2)
      (anisotropicMask_range _ _ _ _ _ _ _ _ hm).1
  rw [tintedGlass_response _ _ _ _ _ _ _ _ _ _ hq]
  change _ ≤ capBand.indicator (fun p => uniformAlbedoResponse (cos θ) a η p.1 p.2) q
  rw [Set.indicator_of_mem hq, uniformAlbedoResponse_eq_physical]
  exact add_le_add_right (mul_le_of_le_one_left hT (thickTint_unit c d s).2) _

/-- SPEC: MaterialX.PBRSpec.md L284-350. Compensate both branches of the
interface by the same factor, which may exceed one. -/
def compensatedGlass (θ a η : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (c d s k : ℝ)
    (hk : 0 ≤ k) (hb : k * visibleNormalAlbedo (cos θ) a η ≤ 1) :
    EnergyLobe capInputMeasure where
  response q := k * (tintedGlass θ a η he ht ht1 c d s).response q
  integrable := (tintedGlass θ a η he ht ht1 c d s).integrable.const_mul k
  nonneg q := mul_nonneg hk ((tintedGlass θ a η he ht ht1 c d s).nonneg q)
  budget := by
    rw [directionalEnergy, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (tintedGlass_le_clear θ a η ha he ht ht1 c d s) hk).trans hb

theorem compensated_energy (θ a η : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (c d s k : ℝ)
    (hk : 0 ≤ k) (hb : k * visibleNormalAlbedo (cos θ) a η ≤ 1) :
    (compensatedGlass θ a η ha he ht ht1 c d s k hk hb).energy =
      k * (tintedGlass θ a η he ht ht1 c d s).energy :=
  integral_const_mul _ _

/-- SPEC: MaterialX.PBRSpec.md L284-350. Optional EXT-001 lookup on rational
inputs. The renderer's table-free LightBSDF uses factor one. -/
def tableGain (μ a η : Rat) : Rat :=
  binary64NativeScale (executableLookup installedEntryQ μ a η)

theorem tableGain_safe (cert : UsefulInstalledAlbedoCertificates)
    (μ a η : Rat) (hm : 0 < μ) (ha : 0 < a) (he : 0 ≤ η) :
    0 ≤ (tableGain μ a η : ℝ) ∧
    (tableGain μ a η : ℝ) * visibleNormalAlbedo μ a η ≤ 1 := by
  refine ⟨?_, useful_certificates_rounded_scale_energy cert μ a η hm ha he⟩
  exact_mod_cast binary64_scale_nonneg _ (installedLookup_lower μ a η)

/-- At positive clear albedo, exact reciprocal compensation restores unit
energy for a white channel, at every depth and distance. -/
theorem compensated_white (θ a η : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (d s : ℝ)
    (hE : 0 < visibleNormalAlbedo (cos θ) a η) :
    (compensatedGlass θ a η ha he ht ht1 1 d s (visibleNormalAlbedo (cos θ) a η)⁻¹
      (inv_nonneg.mpr hE.le) (inv_mul_cancel₀ hE.ne').le).energy = 1 := by
  have htint : thickTint 1 d s = 1 := by simp [thickTint, clamp01]
  rw [compensated_energy, tintedGlass_energy _ _ _ ha]
  simp only [htint, one_mul, add_sub_cancel]
  exact inv_mul_cancel₀ hE.ne'

/-- SPEC: MaterialX.PBRSpec.md L284-350. The table applies to the exact
parameter triple. Rounding a real input into a different cell is excluded. -/
def tableSurface (U : SplitSumUpper) (cert : UsefulInstalledAlbedoCertificates)
    (p : Params) (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (μ a η : Rat) (hm : (μ : ℝ) = cos θ) (ha : (a : ℝ) = alphaOf p.specular_roughness)
    (he : (η : ℝ) = etaOf p.specular_ior inside) (i : Fin 3) : EnergyLobe sampleMeasure := by
  have hμ : 0 < (μ : ℝ) := hm.symm ▸ cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  have hα : 0 < (a : ℝ) := ha.symm ▸ alphaOf_pos _
  have hη : 0 ≤ (η : ℝ) := he.symm ▸ etaOf_nonneg _ _
  have safe := tableGain_safe cert μ a η (by exact_mod_cast hμ)
    (by exact_mod_cast hα) (by exact_mod_cast hη)
  rw [hm, ha, he] at safe
  exact surfaceWithGlass U (wall p θ i) p
    (compensatedGlass θ _ _ (alphaOf_pos p.specular_roughness)
      (etaOf_nonneg p.specular_ior inside) ht ht1 (p.transmission_color i) d s
      (tableGain μ a η) safe.1 safe.2) θ ht ht1 i

theorem tableSurface_energy (U : SplitSumUpper) (cert : UsefulInstalledAlbedoCertificates)
    (p : Params) (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (μ a η : Rat) (hm : (μ : ℝ) = cos θ) (ha : (a : ℝ) = alphaOf p.specular_roughness)
    (he : (η : ℝ) = etaOf p.specular_ior inside) :
    IntegratedBsdfBudget sampleMeasure
      (energyLobesBsdf (tableSurface U cert p inside d s θ ht ht1 μ a η hm ha he)) :=
  energyLobesBsdf_budget _

end
end MtlxSpec.LightBsdf
