import MtlxSpec.InlineHalfResponse

/-! Midpoint Taylor remainder from uniformly correct actual second jets.
SPEC: MaterialX.PBRSpec.md L319-350
C1 regularity is proved from derivative correctness throughout the interval;
the second derivative need only exist and satisfy the checked bound. No C2
assumption is inferred from a single point and no endpoint is extrapolated.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace RealSecondJet

theorem derivWithin_value_eq_first (j : RealSecondJet) (a b : ℝ) (hab : a<b)
    (hc : ∀ x∈Icc a b, j.CorrectAt x) :
    EqOn (derivWithin j.value (Icc a b)) j.first (Icc a b) := by
  intro x hx
  exact (hc x hx).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

theorem contDiffOn_one_of_correct (j : RealSecondJet) (a b : ℝ) (hab : a<b)
    (hc : ∀ x∈Icc a b, j.CorrectAt x) : ContDiffOn ℝ 1 j.value (Icc a b) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
  refine ⟨fun x hx => (hc x hx).1.differentiableAt.differentiableWithinAt,?_⟩
  have hf : ContinuousOn j.first (Icc a b) := fun x hx => (hc x hx).2.continuousAt.continuousWithinAt
  exact hf.congr (j.derivWithin_value_eq_first a b hab hc)

theorem iteratedDerivWithin_two_eq_second (j : RealSecondJet) (a b : ℝ) (hab : a<b)
    (hc : ∀ x∈Icc a b, j.CorrectAt x) (x : ℝ) (hx : x∈Icc a b) :
    iteratedDerivWithin 2 j.value (Icc a b) x=j.second x := by
  rw [show (2:Nat)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  exact ((hc x hx).2.hasDerivWithinAt.congr_of_mem
    (j.derivWithin_value_eq_first a b hab hc) hx).derivWithin (uniqueDiffOn_Icc hab x hx)

theorem taylor_remainder_of_correct (j : RealSecondJet) (a b m M : ℝ)
    (hm : m∈Icc a b) (hc : ∀ x∈Icc a b, j.CorrectAt x)
    (hM : ∀ x∈Icc a b, |j.second x|≤M) (x : ℝ) (hx : x∈Icc a b) :
    |j.value x-(j.value m+j.first m*(x-m))|≤M/2*(x-m)^2 := by
  by_cases heq : m=x
  · subst x
    simp
  have hlt : min m x<max m x := min_lt_max.mpr heq
  have hsub : uIcc m x⊆Icc a b := by
    intro y hy
    exact ⟨(le_min hm.1 hx.1).trans hy.1,hy.2.trans (max_le hm.2 hx.2)⟩
  have hcorrect : ∀ y∈Icc (min m x) (max m x), j.CorrectAt y := fun y hy => hc y (hsub hy)
  have hf := j.contDiffOn_one_of_correct (min m x) (max m x) hlt hcorrect
  have hdeq := j.derivWithin_value_eq_first (min m x) (max m x) hlt hcorrect
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 1 j.value (uIcc m x)) (uIoo m x) := by
    rw [iteratedDerivWithin_one]
    intro y hy
    exact ((hc y (hsub (Ioo_subset_Icc_self hy))).2.hasDerivWithinAt.congr_of_mem
      (fun t ht => hdeq (Ioo_subset_Icc_self ht)) hy).differentiableWithinAt
  obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange (n := 1) heq hf hd
  have hderiv : derivWithin j.value (uIcc m x) m=j.first m := hdeq left_mem_uIcc
  have hpoly : taylorWithinEval j.value 1 (uIcc m x) m x=j.value m+j.first m*(x-m) := by
    rw [show (1:Nat)=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,inv_one,
      pow_one,one_mul,iteratedDerivWithin_one,smul_eq_mul,hderiv]
    ring
  have hdd : iteratedDerivWithin (1+1) j.value (uIcc m x) y=j.second y :=
    j.iteratedDerivWithin_two_eq_second (min m x) (max m x) hlt hcorrect y (Ioo_subset_Icc_self hy)
  rw [hpoly,hdd] at hr
  have hb := hM y (hsub (Ioo_subset_Icc_self hy))
  calc
    |j.value x-(j.value m+j.first m*(x-m))|=|j.second y| *(x-m)^2/2 := by
      rw [hr]
      norm_num [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x-m))]
    _≤M*(x-m)^2/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (by norm_num)
    _=M/2*(x-m)^2 := by ring

end RealSecondJet

end MtlxSpec.Certified
