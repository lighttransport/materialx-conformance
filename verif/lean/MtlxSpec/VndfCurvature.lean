import MtlxSpec.VndfMidpoint
import Mathlib.Analysis.Calculus.Taylor

/-! Curvature certificates discharge the midpoint Taylor remainder contract.
SPEC: MaterialX.PBRSpec.md L319-350
Smoothness and actual second-derivative bounds are explicit. No sampled
curvature value is treated as a bound throughout a material cell.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem curvature_taylor_remainder (f : ℝ → ℝ) (a b m slope M : ℝ)
    (hm : m∈Icc a b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hd : HasDerivAt f slope m)
    (hM : ∀ y∈Icc a b, |iteratedDeriv 2 f y|≤M)
    (x : ℝ) (hx : x∈Icc a b) :
    |f x-(f m+slope*(x-m))|≤M/2*(x-m)^2 := by
  by_cases heq : m=x
  · subst x
    simp
  have hsub : uIcc m x⊆Icc a b := by
    intro y hy
    change min m x≤y ∧ y≤max m x at hy
    exact ⟨(le_min hm.1 hx.1).trans hy.1,hy.2.trans (max_le hm.2 hx.2)⟩
  obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) heq (hf.mono hsub)
  have hderiv : derivWithin f (uIcc m x) m=slope :=
    hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc heq) m left_mem_uIcc)
  have hpoly : taylorWithinEval f 1 (uIcc m x) m x=f m+slope*(x-m) := by
    rw [show (1:Nat)=0+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,inv_one,
      pow_one,one_mul,iteratedDerivWithin_one,smul_eq_mul,hderiv]
    ring
  rw [hpoly] at hr
  have hy' : y∈Icc a b := hsub (Ioo_subset_Icc_self hy)
  have hb := hM y hy'
  calc
    |f x-(f m+slope*(x-m))|=|iteratedDeriv 2 f y| *(x-m)^2/2 := by
      rw [hr]
      norm_num [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (x-m))]
    _≤M*(x-m)^2/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (by norm_num)
    _=M/2*(x-m)^2 := by ring

theorem curvature_midpoint_integral_error (f : ℝ → ℝ) (a b slope M : ℝ) (hab : a≤b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hd : HasDerivAt f slope ((a+b)/2))
    (hM : ∀ y∈Icc a b, |iteratedDeriv 2 f y|≤M) :
    |(∫ x in a..b, f x)-(b-a)*f ((a+b)/2)|≤M*(b-a)^3/24 := by
  have hm : (a+b)/2∈Icc a b := ⟨by linarith,by linarith⟩
  have hi : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab
  exact midpoint_taylor_integral_error f a b slope M hab hi
    (curvature_taylor_remainder f a b _ slope M hm hf hd hM)

theorem curvature_tensor_midpoint_error (f : ℝ → ℝ → ℝ) (a b c d su Mu Mv : ℝ)
    (sv : ℝ → ℝ) (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u∈Icc a b, IntervalIntegrable (f u) volume c d)
    (ho : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (hu : ContDiffOn ℝ 2 (fun u => f u ((c+d)/2)) (Icc a b))
    (hv : ∀ u∈Icc a b, ContDiffOn ℝ 2 (f u) (Icc c d))
    (hdu : HasDerivAt (fun u => f u ((c+d)/2)) su ((a+b)/2))
    (hdv : ∀ u∈Icc a b, HasDerivAt (f u) (sv u) ((c+d)/2))
    (hMu : ∀ u∈Icc a b, |iteratedDeriv 2 (fun u => f u ((c+d)/2)) u|≤Mu)
    (hMv : ∀ u∈Icc a b, ∀ v∈Icc c d, |iteratedDeriv 2 (f u) v|≤Mv) :
    |uvRectangleIntegral f a b c d-(b-a)*(d-c)*f ((a+b)/2) ((c+d)/2)|≤
      (b-a)*(d-c)*(Mu*(b-a)^2+Mv*(d-c)^2)/24 := by
  have hmu : (a+b)/2∈Icc a b := ⟨by linarith,by linarith⟩
  have hmv : (c+d)/2∈Icc c d := ⟨by linarith,by linarith⟩
  have hm : IntervalIntegrable (fun u => f u ((c+d)/2)) volume a b :=
    hu.continuousOn.intervalIntegrable_of_Icc hab
  exact tensor_midpoint_integral_error f a b c d su Mu Mv sv hab hcd hi ho hm
    (curvature_taylor_remainder _ a b _ su Mu hmu hu hdu hMu)
    (fun u hux => curvature_taylor_remainder _ c d _ (sv u) Mv hmv (hv u hux) (hdv u hux) (hMv u hux))

end MtlxSpec.Certified
