import MtlxSpec.CheckedReflectionRoundoff

/-! Incidence, Snell discriminant and transmission perturbation.
SPEC: MaterialX.PBRSpec.md L319-350
Critical-angle margins and outgoing instruction roundoff remain explicit.
-/
namespace MtlxSpec.Certified
open Real MtlxSpec.Transport Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def snellDiscriminant (eta c : ℝ) : ℝ := 1-eta^2*(1-c^2)

theorem snellDiscriminant_error (eta c actual d : ℝ)
    (hc : 0 ≤ c ∧ c ≤ 1) (ha : 0 ≤ actual ∧ actual ≤ 1) (he : |actual-c| ≤ d) :
    |snellDiscriminant eta actual-snellDiscriminant eta c| ≤ 2*eta^2*d := by
  have hs : |actual+c| ≤ 2 := by rw [abs_of_nonneg (by linarith)];linarith
  have hsq : |actual^2-c^2| ≤ 2*d := by
    rw [show actual^2-c^2=(actual-c)*(actual+c) by ring,abs_mul]
    have hh := mul_le_mul he hs (abs_nonneg _) ((abs_nonneg _).trans he)
    nlinarith
  have hid : snellDiscriminant eta actual-snellDiscriminant eta c=eta^2*(actual^2-c^2) := by
    unfold snellDiscriminant
    ring
  rw [hid,abs_mul,abs_of_nonneg (sq_nonneg eta)]
  have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg eta)
  nlinarith

theorem snell_transmission_stable (ideal actual E : ℝ) (he : |actual-ideal| ≤ E)
    (hm : E < ideal) : 0 < actual := by linarith [(abs_le.mp he).1]

theorem snell_tir_stable (ideal actual E : ℝ) (he : |actual-ideal| ≤ E)
    (hm : ideal+E ≤ 0) : actual ≤ 0 := by linarith [(abs_le.mp he).2]

theorem snellRoot_error_away (eta c actual d m : ℝ)
    (hc : 0 ≤ c ∧ c ≤ 1) (ha : 0 ≤ actual ∧ actual ≤ 1) (he : |actual-c| ≤ d)
    (hm : 0 < m) (hg : m^2 ≤ snellDiscriminant eta c)
    (hga : 0 ≤ snellDiscriminant eta actual) :
    |snellRoot eta actual-snellRoot eta c| ≤ (2*eta^2*d)/m := by
  have hg0 : 0 ≤ snellDiscriminant eta c := (sq_nonneg m).trans hg
  have hmargin : m ≤ Real.sqrt (snellDiscriminant eta c) := Real.le_sqrt_of_sq_le hg
  apply nonnegative_root_error_away _ _ _ m (sqrt_nonneg _) (sqrt_nonneg _) hm
  · change m ≤ Real.sqrt (snellDiscriminant eta actual)+Real.sqrt (snellDiscriminant eta c)
    linarith [sqrt_nonneg (snellDiscriminant eta actual)]
  · change |(Real.sqrt (snellDiscriminant eta actual))^2-(Real.sqrt (snellDiscriminant eta c))^2| ≤ _
    rw [Real.sq_sqrt hga,Real.sq_sqrt hg0]
    exact snellDiscriminant_error eta c actual d hc ha he

theorem snellScale_error_away (eta c actual d m : ℝ) (heta : 0 ≤ eta)
    (hc : 0 ≤ c ∧ c ≤ 1) (ha : 0 ≤ actual ∧ actual ≤ 1) (he : |actual-c| ≤ d)
    (hm : 0 < m) (hg : m^2 ≤ snellDiscriminant eta c)
    (hga : 0 ≤ snellDiscriminant eta actual) :
    |snellScale eta actual-snellScale eta c| ≤ eta*d+(2*eta^2*d)/m := by
  have hr := snellRoot_error_away eta c actual d m hc ha he hm hg hga
  have hp : |eta*(actual-c)| ≤ eta*d := by
    rw [abs_mul,abs_of_nonneg heta]
    exact mul_le_mul_of_nonneg_left he heta
  have hid : snellScale eta actual-snellScale eta c=eta*(actual-c)-(snellRoot eta actual-snellRoot eta c) := by
    unfold snellScale
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add hp hr)

theorem snellScale_abs_bound (eta c : ℝ) (heta : 0 ≤ eta) (hc : 0 ≤ c ∧ c ≤ 1) :
    |snellScale eta c| ≤ eta+1 := by
  have hg : snellDiscriminant eta c ≤ 1 := by
    unfold snellDiscriminant
    nlinarith [mul_nonneg (sq_nonneg eta) (by nlinarith : 0 ≤ 1-c^2)]
  have hr : Real.sqrt (snellDiscriminant eta c) ≤ 1 := by
    by_cases h : 0 ≤ snellDiscriminant eta c
    · have hh := Real.sq_sqrt h
      nlinarith [sqrt_nonneg (snellDiscriminant eta c)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
      norm_num
  have hp : |eta*c| ≤ eta := by rw [abs_mul,abs_of_nonneg heta,abs_of_nonneg hc.1];nlinarith
  have hh := abs_sub (eta*c) (snellRoot eta c)
  have hroot : |snellRoot eta c| ≤ 1 := by simpa [snellRoot,snellDiscriminant,abs_of_nonneg (sqrt_nonneg _)] using hr
  exact hh.trans (add_le_add hp hroot)

noncomputable def snellRawFromCos (eta c : ℝ) (v h : Vec) : Vec :=
  fun k => snellScale eta c*h k-eta*v k

theorem snellRawFromCos_eq_transmitted (eta : ℝ) (v h : Vec) :
    snellRawFromCos eta (dot v h) v h=transmitted eta v h := rfl

theorem snellRaw_error_away (eta c actual d m e : ℝ) (v h ha : Vec)
    (heta : 0 ≤ eta) (hc : 0 ≤ c ∧ c ≤ 1) (hca : 0 ≤ actual ∧ actual ≤ 1)
    (hec : |actual-c| ≤ d) (hm : 0 < m) (hg : m^2 ≤ snellDiscriminant eta c)
    (hga : 0 ≤ snellDiscriminant eta actual) (hh : ∀ k, |h k| ≤ 1)
    (he : ∀ k, |ha k-h k| ≤ e) (he1 : e ≤ 1) (k : Fin 3) :
    |snellRawFromCos eta actual v ha k-snellRawFromCos eta c v h k| ≤
      2*(eta*d+(2*eta^2*d)/m)+(eta+1)*e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he 0)
  have hbound : |ha k| ≤ 2 := by
    have ht := abs_sub_le (ha k) (h k) 0
    simp only [sub_zero] at ht
    linarith [he k,hh k]
  have hs := snellScale_error_away eta c actual d m heta hc hca hec hm hg hga
  have hp := mul_le_mul hs hbound (abs_nonneg (ha k)) ((abs_nonneg _).trans hs)
  have hq := mul_le_mul (snellScale_abs_bound eta c heta hc) (he k) (abs_nonneg _) (by linarith : 0 ≤ eta+1)
  have hid : snellRawFromCos eta actual v ha k-snellRawFromCos eta c v h k=
      (snellScale eta actual-snellScale eta c)*ha k+snellScale eta c*(ha k-h k) := by
    unfold snellRawFromCos
    ring
  rw [hid]
  have ht := abs_add_le ((snellScale eta actual-snellScale eta c)*ha k) (snellScale eta c*(ha k-h k))
  rw [abs_mul,abs_mul] at ht
  nlinarith

theorem clamped_incidence_error (v h actual : Vec) (roundedDot : Bits) (e rho : ℝ)
    (hv : ∀ k, |v k| ≤ 1) (he : ∀ k, |actual k-h k| ≤ e)
    (hc : 0 ≤ dot v h ∧ dot v h ≤ 1) (hf : exponent roundedDot<255)
    (hr : |(value roundedDot:ℝ)-dot v actual| ≤ rho) :
    |(value (clampUnitF32 roundedDot):ℝ)-dot v h| ≤ rho+3*e := by
  have hd : |dot v actual-dot v h| ≤ 3*e := by
    have ht := dot_component_abs_bound v (actual-h) 1 e hv (by simpa using he) (by norm_num)
    have hid : dot v actual-dot v h=dot v (actual-h) := by unfold dot;simp;ring
    simpa only [hid,mul_one] using ht
  exact (clampUnitF32_error_le roundedDot _ hc hf).trans
    ((abs_sub_le _ _ _).trans (add_le_add hr hd))

theorem clamped_snellDiscriminant_error (eta : ℝ) (v h actual : Vec)
    (roundedDot : Bits) (e rho : ℝ) (hv : ∀ k, |v k| ≤ 1)
    (he : ∀ k, |actual k-h k| ≤ e) (hc : 0 ≤ dot v h ∧ dot v h ≤ 1)
    (hf : exponent roundedDot<255) (hr : |(value roundedDot:ℝ)-dot v actual| ≤ rho) :
    |snellDiscriminant eta (value (clampUnitF32 roundedDot))-snellDiscriminant eta (dot v h)| ≤
      2*eta^2*(rho+3*e) := by
  have hp := clampUnitF32_range roundedDot
  apply snellDiscriminant_error eta _ _ _ hc
  · exact ⟨by exact_mod_cast hp.2.1,by exact_mod_cast hp.2.2⟩
  · exact clamped_incidence_error v h actual roundedDot e rho hv he hc hf hr

end MtlxSpec.Certified
