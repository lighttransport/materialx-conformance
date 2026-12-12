import MtlxSpec.Extension.LightBsdfWeights
import MtlxSpec.AlbedoOutgoingPower

/-! EXT-SUPPORT: EXT-003 — directional albedo without symbolic Lambert terms. -/
namespace MtlxSpec.LightBsdf
open Real MeasureTheory Transport Certified Set
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L461-476. The zero-roughness EON specialization
integrates to the authored albedo at every view. -/
theorem lambert_energy (ρ θ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ < π/2) :
    (lambert ρ θ h0 h1 ht ht').energy = ρ := by
  change (∫ u, (Ioo 0 (π/2)).indicator (fun x => eonSingleKernel ρ 0 θ x +
    eonMultipleKernel ρ 0 θ x) u ∂polarMeasure) = _
  trans ∫ u in (0:ℝ)..π/2, 2*ρ*(cos u*sin u)
  · rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [indicator_of_mem hu, eon_zero_roughness_kernel]
    ring
  · rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_hemisphere]
    ring

theorem glass_energy (μ α η : ℝ) (hm : 0 < μ) (ha : 0 < α) (he : 0 ≤ η) :
    (glassLobe μ α η hm he).energy = visibleNormalAlbedo μ α η := by
  rw [visibleNormalAlbedo_eq_uv _ _ _ hm ha he,
    ← capInputMeasure_integral_eq_uv _ (uniformAlbedoResponse_integrable μ α η hm he)]
  apply integral_congr_ae
  filter_upwards [capBand_ae] with q hq
  exact indicator_of_mem hq (fun p : ℝ × ℝ => uniformAlbedoResponse μ α η p.1 p.2)

/-- SPEC: MaterialX.PBRSpec.md L572-590. The thin part retains the microfacet Fresnel split and channel tint. -/
def thinAlbedo (W : ThinWall) (μ α : ℝ) : ℝ :=
  ∫ q, W.keep q * reflResponse μ α 1 q.1 q.2 ∂capInputMeasure

theorem thin_energy (W : ThinWall) (α θ : ℝ) (ht : 0 ≤ θ) (ht' : θ < π/2) :
    (thinGlass W α θ ht ht').energy = thinAlbedo W (cos θ) α := by
  apply integral_congr_ae
  filter_upwards [capBand_ae] with q hq
  exact indicator_of_mem hq (fun p : ℝ × ℝ => W.keep p * reflResponse (cos θ) α 1 p.1 p.2)

/-- SPEC: MaterialX.PBRSpec.md L375-389. Certified graph with a supplied thick albedo.
All incidence-independent colour and coverage factors are explicit. -/
def stackAlbedo (W : ThinWall) (p : Params) (thick μ : ℝ) (i : Fin 3) : ℝ :=
  let α := alphaOf p.specular_roughness
  let bc := clamp01 (p.base_color i)
  let s := clamp01 p.subsurface_weight
  let t := clamp01 p.transmission_weight
  let m := clamp01 p.base_metalness
  let ρ := (1-s)*(clamp01 p.base_weight*bc) + s*clamp01 (p.subsurface_color i)
  let op := reflAlbedo μ α (clamp01 p.specular_weight*f0Of p.specular_ior) + specThroughput p μ*ρ
  let glass := if p.geometry_thin_walled then
      thinAlbedo W μ α + whiteThroughput p μ *
        (W.back + (1-W.back)*clamp01 (p.transmission_color i))
    else thick
  let metal := reflAlbedo μ α bc + whiteThroughput p μ*bc
  clamp01 p.coat_weight * reflAlbedo μ (alphaOf p.coat_roughness) (f0Of p.coat_ior) +
    coatThroughput p μ i * ((1-m)*((1-t)*op+t*glass)+m*metal)

theorem stack_energy_closed (cert : ReflBoundCertificates) (W : ThinWall) (p : Params)
    (l : EnergyLobe capInputMeasure) (θ : ℝ) (ht : 0 ≤ θ) (ht' : θ < π/2) (i : Fin 3) :
    (surfaceWithGlass (certifiedUpper cert) W p l θ ht ht' i).energy =
      stackAlbedo W p l.energy (cos θ) i := by
  unfold surfaceWithGlass coatLobe stackAlbedo coatThroughput specThroughput whiteThroughput
  cases hthin : p.geometry_thin_walled <;>
    simp only [EnergyLobe.boundLayer_energy, EnergyLobe.mix_energy, EnergyLobe.scale_energy,
      EnergyLobe.inl_energy, EnergyLobe.inr_energy, certifiedUpper_upper, certifiedUpper_upperA,
      ite_true, ite_false, Bool.false_eq_true, lambert_energy, ggx_energy, thin_energy] <;> ring

/-- SPEC: MaterialX.PBRSpec.md L375-389. Specialization to clear thick glass. -/
def directionalAlbedo (W : ThinWall) (p : Params) (inside : Bool) (μ : ℝ) (i : Fin 3) : ℝ :=
  stackAlbedo W p (visibleNormalAlbedo μ (alphaOf p.specular_roughness)
    (etaOf p.specular_ior inside)) μ i

theorem surface_energy_closed (cert : ReflBoundCertificates) (W : ThinWall) (p : Params)
    (inside : Bool) (θ : ℝ) (ht : 0 ≤ θ) (ht' : θ < π/2) (i : Fin 3) :
    (surface (certifiedUpper cert) W p inside θ ht ht' i).energy =
      directionalAlbedo W p inside (cos θ) i := by
  unfold surface directionalAlbedo
  rw [stack_energy_closed, glass_energy _ _ _ _ (alphaOf_pos _)]

end
end MtlxSpec.LightBsdf
