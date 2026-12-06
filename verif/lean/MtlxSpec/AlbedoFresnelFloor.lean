import MtlxSpec.AlbedoUniformBudget
import MtlxSpec.DielectricFresnelLower

namespace MtlxSpec.Certified
open MtlxSpec.Transport Real
set_option maxHeartbeats 3000000

/-- A normalized real vector has squared length at most one, including zero. -/
theorem normalizedReal_length_le_one (v : Vec) : dot (normalizedReal v) (normalizedReal v) ≤ 1 := by
  by_cases hp : 0 < dot v v
  · exact (normalizedReal_unit v hp).le
  · have hz : dot v v = 0 := by
      have hn : 0 ≤ dot v v := by
        unfold dot
        nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
      exact le_antisymm (le_of_not_gt hp) hn
    have hzero : normalizedReal v = (fun _ => 0) := by
      funext k
      unfold normalizedReal
      rw [hz]
      simp
    rw [hzero]
    norm_num [dot]

theorem albedoView_unit (mu : ℝ) (hm : 0 ≤ mu) (hm1 : mu ≤ 1) :
    dot (albedoView mu) (albedoView mu) = 1 := by
  have hs := sq_sqrt (show 0 ≤ 1-mu^2 by nlinarith)
  change sqrt (1-mu^2)*sqrt (1-mu^2)+0*0+mu*mu=1
  nlinarith

theorem albedoCap_incidence_le_one (mu alpha u v : ℝ) (hm : 0 ≤ mu) (hm1 : mu ≤ 1) :
    dot (albedoView mu) (anisotropicCapHalf alpha alpha (albedoView mu) u v) ≤ 1 := by
  let view := albedoView mu
  let half := anisotropicCapHalf alpha alpha view u v
  have hv : dot view view = 1 := albedoView_unit mu hm hm1
  have hh : dot half half ≤ 1 := normalizedReal_length_le_one _
  have hz : 0 ≤ dot (fun k => view k-half k) (fun k => view k-half k) := by
    unfold dot
    nlinarith [sq_nonneg (view 0-half 0),sq_nonneg (view 1-half 1),sq_nonneg (view 2-half 2)]
  change dot view half ≤ 1
  unfold dot at hv hh hz ⊢
  nlinarith

/-- Computable conservative floor on an eta interval. A slab crossing one
has no positive universal Fresnel floor. -/
def rationalFresnelFloor (lo hi : Rat) : Rat :=
  if 1 ≤ lo then ((lo-1)/(hi+1))^2/2
  else if 0 ≤ hi ∧ hi ≤ 1 then ((1-hi)/(hi+1))^2/2
  else 0

theorem rationalFresnelFloor_nonneg (lo hi : Rat) : 0 ≤ rationalFresnelFloor lo hi := by
  unfold rationalFresnelFloor
  split_ifs <;> positivity

theorem rationalFresnelFloor_sound (lo hi : Rat) (eta c : ℝ)
    (he : (lo:ℝ) ≤ eta ∧ eta ≤ (hi:ℝ)) (he0 : 0 ≤ eta) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (rationalFresnelFloor lo hi:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta c := by
  have hf := MtlxSpec.nativeDielectricPowerFresnel_lower eta c he0 hc hc1
  have hden : 0 < eta+1 := by linarith
  have hhi : 0 < (hi:ℝ)+1 := by linarith [he.2]
  unfold rationalFresnelFloor
  split_ifs with hlo hsmall
  · have hl : (1:ℝ) ≤ lo := by exact_mod_cast hlo
    have hq : 0 ≤ ((lo:ℝ)-1)/((hi:ℝ)+1) := div_nonneg (by linarith) hhi.le
    have hratio : ((lo:ℝ)-1)/((hi:ℝ)+1) ≤ (eta-1)/(eta+1) := by
      apply (div_le_div_iff₀ hhi hden).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr he.1) hhi.le,
        mul_nonneg (by linarith : 0 ≤ (lo:ℝ)-1) (sub_nonneg.mpr he.2)]
    have hsum : 0 ≤ (eta-1)/(eta+1)+((lo:ℝ)-1)/((hi:ℝ)+1) := by linarith
    have hb := mul_nonneg (sub_nonneg.mpr hratio) hsum
    simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
    unfold MtlxSpec.interfacePower at hf
    nlinarith
  · have hl : (hi:ℝ) ≤ 1 := by exact_mod_cast hsmall.2
    have hq : 0 ≤ (1-(hi:ℝ))/((hi:ℝ)+1) := div_nonneg (by linarith) hhi.le
    have hratio : (1-(hi:ℝ))/((hi:ℝ)+1) ≤ (1-eta)/(eta+1) := by
      apply (div_le_div_iff₀ hhi hden).mpr
      nlinarith [he.2]
    have hsum : 0 ≤ (1-eta)/(eta+1)+(1-(hi:ℝ))/((hi:ℝ)+1) := by linarith
    have hb := mul_nonneg (sub_nonneg.mpr hratio) hsum
    have hpower : ((1-eta)/(eta+1))^2 = MtlxSpec.interfacePower eta 1 := by
      unfold MtlxSpec.interfacePower
      rw [show 1-eta = -(eta-1) by ring,neg_div,neg_sq]
    have hs : ((1-(hi:ℝ))/((hi:ℝ)+1))^2 ≤ MtlxSpec.interfacePower eta 1 := by
      rw [← hpower]
      nlinarith [hb]
    simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
    linarith
  · simpa only [Rat.cast_zero] using (MtlxSpec.nativeDielectricPowerFresnel_range eta c he0 hc).1

/-- The analytic floor is enabled only when the parameter box guarantees a
unit physical view; other boxes retain the proved zero floor. -/
def albedoParameterFresnelFloor (params : Fin 3 → IntegralBounds) : Rat :=
  if (params 0).upper ≤ 1 then rationalFresnelFloor (params 2).lower (params 2).upper else 0

theorem albedoParameterFresnelFloor_sound (params : Fin 3 → IntegralBounds)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (he : (params 2).Contains eta)
    (hm0 : 0 < mu) (he0 : 0 ≤ eta) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (albedoParameterFresnelFloor params:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta
      (dot (albedoView mu) (anisotropicCapHalf alpha alpha (albedoView mu) u v)) := by
  have hinc := anisotropicCapHalf_incidence_nonneg alpha alpha (albedoView mu) hm0 u v hv0 hv1
  unfold albedoParameterFresnelFloor
  split_ifs with hm1
  · have hmu1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hm1)
    exact rationalFresnelFloor_sound _ _ eta _ he he0 hinc
      (albedoCap_incidence_le_one mu alpha u v hm0.le hmu1)
  · simpa only [Rat.cast_zero] using (MtlxSpec.nativeDielectricPowerFresnel_range eta _ he0 hinc).1

end MtlxSpec.Certified
