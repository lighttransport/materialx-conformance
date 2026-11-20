import MtlxSpec.GgxNormalPower

namespace MtlxSpec
open Real
set_option maxHeartbeats 3000000

/-- A conservative analytic Fresnel floor from the s-polarized component.
SPEC: MaterialX.PBRSpec.md L572-590
The unpolarized result is at least half the normal-incidence interface power. -/
theorem nativeDielectricPowerFresnel_lower (eta c : ℝ)
    (he : 0 ≤ eta) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    interfacePower eta 1 / 2 ≤ nativeDielectricPowerFresnel eta c := by
  have hnormal := interfacePower_range eta 1 he (by norm_num)
  unfold nativeDielectricPowerFresnel
  split_ifs with htir
  · linarith [hnormal.2]
  · let r := sqrt (1-eta^2*(1-c^2))
    have hr : 0 < r := sqrt_pos.mpr (lt_of_not_ge htir)
    have hrsq : r^2 = 1-eta^2*(1-c^2) := sq_sqrt (le_of_lt (lt_of_not_ge htir))
    have hden : 0 < eta*c+r := by nlinarith [mul_nonneg he hc]
    have he1 : 0 < eta+1 := by linarith
    have hp := interfacePower_range c (eta*r) hc (mul_nonneg he hr.le)
    have hs : interfacePower eta 1 ≤ interfacePower (eta*c) r := by
      by_cases hge : 1 ≤ eta
      · have hrc : r ≤ c := by
          have h1 : 0 ≤ 1-c^2 := by nlinarith
          have h2 : 0 ≤ (eta^2-1)*(1-c^2) := mul_nonneg (by nlinarith) h1
          nlinarith
        have hq : 0 ≤ (eta-1)/(eta+1) := div_nonneg (by linarith) he1.le
        have hratio : (eta-1)/(eta+1) ≤ (eta*c-r)/(eta*c+r) := by
          apply (div_le_div_iff₀ he1 hden).mpr
          nlinarith [mul_nonneg he (sub_nonneg.mpr hrc)]
        have hsum : 0 ≤ (eta*c-r)/(eta*c+r)+(eta-1)/(eta+1) := by linarith
        have hsquare := mul_nonneg (sub_nonneg.mpr hratio) hsum
        unfold interfacePower
        nlinarith
      · have hel : eta ≤ 1 := le_of_not_ge hge
        have hcr : c ≤ r := by
          have h1 : 0 ≤ 1-c^2 := by nlinarith
          have h2 : 0 ≤ (1-eta^2)*(1-c^2) := mul_nonneg (by nlinarith) h1
          nlinarith
        have hq : 0 ≤ (1-eta)/(eta+1) := div_nonneg (by linarith) he1.le
        have hratio : (1-eta)/(eta+1) ≤ (r-eta*c)/(eta*c+r) := by
          apply (div_le_div_iff₀ he1 hden).mpr
          nlinarith [mul_nonneg he (sub_nonneg.mpr hcr)]
        have hsum : 0 ≤ (r-eta*c)/(eta*c+r)+(1-eta)/(eta+1) := by linarith
        have hsquare := mul_nonneg (sub_nonneg.mpr hratio) hsum
        have hleft : ((1-eta)/(eta+1))^2 = interfacePower eta 1 := by
          unfold interfacePower
          rw [show 1-eta = -(eta-1) by ring,neg_div,neg_sq]
        have hright : ((r-eta*c)/(eta*c+r))^2 = interfacePower (eta*c) r := by
          unfold interfacePower
          rw [show r-eta*c = -(eta*c-r) by ring,neg_div,neg_sq]
        have hb : ((1-eta)/(eta+1))^2 ≤ ((r-eta*c)/(eta*c+r))^2 := by nlinarith [hsquare]
        rwa [hleft,hright] at hb
    change interfacePower eta 1 / 2 ≤ (interfacePower (eta*c) r+interfacePower c (eta*r))/2
    linarith [hp.1]

end MtlxSpec
