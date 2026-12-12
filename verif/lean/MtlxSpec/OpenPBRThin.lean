import MtlxSpec.OpenPBRDiffuse
import MtlxSpec.OpenPBRZeltner
import MtlxSpec.OpenPBRSubsurface

namespace MtlxSpec.OpenPbr
open Real MeasureTheory Set intervalIntegral Transport
noncomputable section
set_option maxHeartbeats 1500000

/-- SPEC: MaterialX.PBRSpec.md L478-497, L2007-2016.
SPEC-ISSUE: LEAN-705 — qualitative Oren–Nayar can overshoot at grazing.
White azimuth marginal using the positive cosine integral of two. -/
def qualitative (r t u : ℝ) :=
  2*orenNayarA r*(cos u*sin u) + (2*orenNayarB r*sin t/π) *
    ((1/max (cos u) (cos t)-1)*(sin u^2*cos u)+sin u^2*cos u)

theorem viewCos {t : ℝ} (h : View t) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩

theorem qualitative_cont (r t : ℝ) (ht : View t) : Continuous (qualitative r t) := by
  have hc := viewCos ht
  unfold qualitative
  have hd (x : ℝ) : max (cos x) (cos t) ≠ 0 := (hc.trans_le (le_max_right _ _)).ne'
  fun_prop (disch := exact hd _)

theorem qualitative_energy (r t : ℝ) (ht : View t) :
    (∫ u in (0:ℝ)..π/2, qualitative r t u) =
      orenNayarA r + (2*orenNayarB r*sin t/π) *
        (t/2-sin t*cos t/2+(1-sin t^3)/(3*cos t)) := by
  have hc := viewCos ht
  have hd (x : ℝ) : max (cos x) (cos t) ≠ 0 := (hc.trans_le (le_max_right _ _)).ne'
  unfold qualitative
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add, integral_cos_mul_sin_hemisphere, eon_polar_integral t ht.1 ht.2,
    integral_sin_sq_cos]
  · rw [sin_pi_div_two,sin_zero]
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop (disch := exact hd _)

theorem qualitative_overshoot :
    1 < ∫ u in (0:ℝ)..π/2, qualitative (1/10) (π/2-1/10) u := by
  let t := π/2-1/10
  have ht : View t := by unfold View t; constructor <;> linarith [pi_gt_three]
  have hc := viewCos ht
  have hc1 : cos t ≤ 1/10 := by
    unfold t; rw [cos_pi_div_two_sub]; exact sin_le (by norm_num)
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hs1 := sin_le_one t
  have hs2 : 0.99 ≤ sin t := by nlinarith [sin_sq_add_cos_sq t]
  have h0 : 0 ≤ (1-sin t^3)/(3*cos t) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hs hs1)) (by positivity)
  have hl : 0.6 ≤ t/2-sin t*cos t/2+(1-sin t^3)/(3*cos t) := by
    have h : 1.4 ≤ t := by unfold t; linarith [pi_gt_three]
    nlinarith
  rw [qualitative_energy _ t ht]
  norm_num [orenNayarA,orenNayarB]
  have hm := mul_le_mul hs2 hl (by norm_num) hs
  generalize t/2-sin t*cos t/2+(1-sin t^3)/(3*cos t) = z at hm ⊢
  field_simp
  nlinarith [pi_lt_d2]

/-- SPEC: MaterialX.PBRSpec.md L2007-2016. Retain the angular shape of thin reflection. -/
def thinReflection (r t : ℝ) (ht : View t) : EnergyLobe polarMeasure :=
  let f := qualitative r t
  normalize ((Ioo 0 (π/2)).indicator f) (by
    have hi : Integrable f polarMeasure :=
      (qualitative_cont r t ht).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact hi.indicator measurableSet_Ioo) (by
    intro u
    by_cases h : u ∈ Ioo 0 (π/2)
    · rw [indicator_of_mem h]
      have cu := viewCos (t := u) ⟨h.1.le,h.2⟩
      have su := sin_nonneg_of_nonneg_of_le_pi h.1.le (by linarith [h.2,pi_pos])
      have st := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
      have ha := (orenNayarAB_bounds r).1
      have ha0 : 0 ≤ orenNayarA r := by linarith
      have hb := (orenNayarAB_bounds r).2.2.1
      have hx : 0 ≤ 1/max (cos u) (cos t)-1 := sub_nonneg.mpr
        ((one_le_div (cu.trans_le (le_max_left _ _))).mpr (max_le (cos_le_one _) (cos_le_one _)))
      unfold f qualitative
      positivity
    · simp [h])

/-- SPEC: MaterialX.PBRSpec.md L2007-2024. Transmission is the foreground input.
The cosine-transmission marginal uses the same projected measure as reflection. -/
def selected (p : OpenPbrParams) (h : p.Valid) (t : ℝ) (ht : View t) : Surface :=
  let cosine := subsurface p h t ht
  if p.geometryThinWalled then
    let r := thinReflection p.baseDiffuseRoughness t ht
    let refl := tint (opaqueLobes (fun _ => r.inl capInputMeasure))
      p.subsurfaceColor h.subsurfaceColor
    let g := p.subsurfaceScatterAnisotropy
    mix refl cosine (openPbrThinWallTransmissionWeight g)
      (openPbrThinWallWeights_bounded g h.subsurfaceScatterAnisotropy.1
        h.subsurfaceScatterAnisotropy.2).2.2
  else cosine

theorem thinWall_graph_weight (g : ℝ) :
    openPbrThinWallTransmissionWeight g = (1+g)/2 := by
  unfold openPbrThinWallTransmissionWeight openPbrThinWallReflectionWeight
  ring

theorem thinWall_endpoints :
    openPbrThinWallTransmissionWeight (-1) = 0 ∧
    openPbrThinWallTransmissionWeight 1 = 1 := by
  norm_num [thinWall_graph_weight]

end
end MtlxSpec.OpenPbr
