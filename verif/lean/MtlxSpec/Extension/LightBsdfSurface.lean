import MtlxSpec.Extension.LightBsdfGlass

/-! EXT-SUPPORT: EXT-003 — RGB surface with concrete glass, absorption and exact
reference throughputs. The physical segment length is supplied by the path tracer. -/
namespace MtlxSpec.LightBsdf
open Real MeasureTheory Transport Certified
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L375-389. Reference throughput using the actual
directional albedo, for comparison with the certified rational approximation. -/
def exactUpper : SplitSumUpper :=
  SplitSumUpper.ofWhite (fun a f θ => reflAlbedo (cos θ) a f)
    (fun _ _ _ _ _ _ _ _ => (ggx_energy _ _ _ _ _ _ _ _).le)
    (fun a θ => reflAlbedo (cos θ) a 1)
    (fun _ _ _ _ _ => (ggx_energy _ _ _ _ _ _ _ _).le)

/-- SPEC: MaterialX.PBRSpec.md L572-590. The thin-wall split always uses exterior
incidence. The thick interface reverses the ratio on exit. -/
def wall (p : Params) (θ : ℝ) (i : Fin 3) : ThinWall :=
  splitWall (cos θ) (alphaOf p.specular_roughness) (etaOf p.specular_ior false)
    (p.transmission_color i) (etaOf_nonneg _ _)

/-- SPEC: MaterialX.PBRSpec.md L2059-2070. Expose transmission depth and segment
length separately so the original parameter record and response vectors remain compatible. -/
def physicalSurface (U : SplitSumUpper) (p : Params) (inside : Bool) (depth distance θ : ℝ)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3) : EnergyLobe sampleMeasure :=
  surfaceWithGlass U (wall p θ i) p
    (tintedGlass θ (alphaOf p.specular_roughness) (etaOf p.specular_ior inside)
      (etaOf_nonneg _ _) ht ht1 (p.transmission_color i) depth distance) θ ht ht1 i

/-- Concrete algebraic energy theorem. No certificate or abstract lobe is required. -/
theorem physical_energy (p : Params) (inside : Bool) (depth distance θ : ℝ)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    IntegratedBsdfBudget sampleMeasure
      (energyLobesBsdf (physicalSurface exactUpper p inside depth distance θ ht ht1)) :=
  energyLobesBsdf_budget _

theorem physical_energy_certified (cert : ReflBoundCertificates) (p : Params) (inside : Bool)
    (depth distance θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    IntegratedBsdfBudget sampleMeasure
      (energyLobesBsdf (physicalSurface (certifiedUpper cert) p inside depth distance θ ht ht1)) :=
  energyLobesBsdf_budget _

theorem thin_ignores_medium (U : SplitSumUpper) (p : Params) (hw : p.geometry_thin_walled = true)
    (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3) :
    physicalSurface U p inside d s θ ht ht1 i =
      surface U (wall p θ i) p false θ ht ht1 i := by
  unfold physicalSurface surface surfaceWithGlass
  simp only [hw, ite_true]

/-- Thick glass contains exactly its reflected energy plus the attenuated
transmitted energy. The first term is independent of the medium. -/
theorem tintedGlass_energy (θ a η : ℝ) (ha : 0 < a) (he : 0 ≤ η)
    (ht : 0 ≤ θ) (ht1 : θ < π/2) (c d s : ℝ) :
    let r := thinAlbedo (splitWall (cos θ) a η 0 he) (cos θ) a
    (tintedGlass θ a η he ht ht1 c d s).energy =
      r + thickTint c d s * (visibleNormalAlbedo (cos θ) a η - r) := by
  dsimp only [tintedGlass]
  rw [EnergyLobe.mix_energy, thin_energy, glass_energy _ _ _ _ ha]
  ring

theorem physical_energy_closed (cert : ReflBoundCertificates) (p : Params) (inside : Bool)
    (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3) :
    let μ := cos θ
    let a := alphaOf p.specular_roughness
    let η := etaOf p.specular_ior inside
    let r := thinAlbedo (splitWall μ a η 0 (etaOf_nonneg _ _)) μ a
    (physicalSurface (certifiedUpper cert) p inside d s θ ht ht1 i).energy =
      stackAlbedo (wall p θ i) p
        (r + thickTint (p.transmission_color i) d s * (visibleNormalAlbedo μ a η - r)) μ i := by
  dsimp only [physicalSurface]
  rw [stack_energy_closed, tintedGlass_energy _ _ _ (alphaOf_pos _)]

end
end MtlxSpec.LightBsdf
