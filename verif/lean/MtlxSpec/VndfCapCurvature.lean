import MtlxSpec.VndfCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual VNDF cap-height radius curvature away from the pole.
SPEC: MaterialX.PBRSpec.md L319-350
The explicit positive radius margin is required; pole cells still need reserves
or a different chart. This is one actual geometry primitive, not full BSDF curvature.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def capRadiusReal (sz v : ℝ) : ℝ := Real.sqrt (1-(capZ sz v)^2)
noncomputable def capRadiusFirst (sz v : ℝ) : ℝ := (1+sz)*capZ sz v/capRadiusReal sz v
noncomputable def capRadiusSecond (sz v : ℝ) : ℝ := -(1+sz)^2/(capRadiusReal sz v)^3

theorem capRadiusReal_hasDerivAt (sz v : ℝ) (hq : 0<1-(capZ sz v)^2) :
    HasDerivAt (capRadiusReal sz) (capRadiusFirst sz v) v := by
  have hz := capZ_deriv sz v
  have hd := ((hasDerivAt_const v (1:ℝ)).sub (hz.pow 2)).sqrt hq.ne'
  have hr : capRadiusReal sz v≠0 := (Real.sqrt_pos.mpr hq).ne'
  convert hd using 1
  · rfl
  · unfold capRadiusFirst
    norm_num only [pow_one,Pi.sub_apply,Pi.pow_apply]
    change (1+sz)*capZ sz v/capRadiusReal sz v=(0-2*capZ sz v*(-(1+sz)))/(2*capRadiusReal sz v)
    field_simp [hr]
    ring

theorem capRadiusFirst_hasDerivAt (sz v : ℝ) (hq : 0<1-(capZ sz v)^2) :
    HasDerivAt (capRadiusFirst sz) (capRadiusSecond sz v) v := by
  have hz := capZ_deriv sz v
  have hd := ((hasDerivAt_const v (1+sz)).mul hz).div (capRadiusReal_hasDerivAt sz v hq)
    (Real.sqrt_pos.mpr hq).ne'
  have hr : capRadiusReal sz v≠0 := (Real.sqrt_pos.mpr hq).ne'
  have hs : (capRadiusReal sz v)^2=1-(capZ sz v)^2 := Real.sq_sqrt hq.le
  convert hd using 1
  · rfl
  · unfold capRadiusSecond capRadiusFirst
    simp only [Pi.mul_apply]
    field_simp [hr]
    linear_combination (1+sz)^2*hs

theorem capRadius_iteratedDeriv_two (sz v : ℝ) (hq : 0<1-(capZ sz v)^2) :
    iteratedDeriv 2 (capRadiusReal sz) v=capRadiusSecond sz v := by
  have hc : Continuous (fun x => 1-(capZ sz x)^2) := by unfold capZ; fun_prop
  have hn : ∀ᶠ x in nhds v, 0<1-(capZ sz x)^2 := hc.continuousAt.eventually (lt_mem_nhds hq)
  have he : deriv (capRadiusReal sz) =ᶠ[nhds v] capRadiusFirst sz :=
    hn.mono (fun x hx => (capRadiusReal_hasDerivAt sz x hx).deriv)
  rw [show (2:Nat)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact (capRadiusFirst_hasDerivAt sz v hq).deriv

theorem capRadius_curvature_bound (sz v m : ℝ) (hs0 : 0≤sz) (hs1 : sz≤1)
    (hm : 0<m) (hmargin : m≤capRadiusReal sz v) :
    |capRadiusSecond sz v|≤4/m^3 := by
  have hr : 0<capRadiusReal sz v := hm.trans_le hmargin
  have hn : (1+sz)^2≤4 := by nlinarith
  have hp : m^3≤(capRadiusReal sz v)^3 := by gcongr
  unfold capRadiusSecond
  rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (pow_pos hr 3)]
  apply (div_le_div_iff₀ (pow_pos hr 3) (pow_pos hm 3)).mpr
  exact (mul_le_mul_of_nonneg_right hn (pow_nonneg hm.le 3)).trans (mul_le_mul_of_nonneg_left hp (by norm_num))

def capCurvatureBoundQ (m : Rat) : Rat := 4/m^3

theorem checkedCapCell_curvature (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat)
    (h : checkCapCell sl sh j0 j1 Z m=true) (s v : ℝ)
    (hs0 : 0≤s) (hs1 : s≤1) (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hv0 : (j0:ℝ)/16777216≤v) (hv1 : v≤(j1:ℝ)/16777216) :
    |iteratedDeriv 2 (capRadiusReal s) v|≤(capCurvatureBoundQ m:ℝ) := by
  have hm := checkCapCell_radial_sound sl sh j0 j1 Z m h s hsl hsh v hv0 hv1
  have hq : 0<1-(capZ s v)^2 := Real.sqrt_pos.mp (hm.1.trans_le hm.2)
  rw [capRadius_iteratedDeriv_two s v hq]
  simpa only [capCurvatureBoundQ,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using
    capRadius_curvature_bound s v (m:ℝ) hs0 hs1 hm.1 hm.2

theorem checkedCapCell_midpoint_error (sl sh : Rat) (j0 j1 : Nat) (Z m : Rat)
    (h : checkCapCell sl sh j0 j1 Z m=true) (s : ℝ)
    (hs0 : 0≤s) (hs1 : s≤1) (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ)) :
    let a : ℝ := (j0:ℝ)/16777216
    let b : ℝ := (j1:ℝ)/16777216
    |(∫ v in a..b, capRadiusReal s v)-(b-a)*capRadiusReal s ((a+b)/2)|≤
      (capCurvatureBoundQ m:ℝ)*(b-a)^3/24 := by
  dsimp only
  have hc : CapCellAccepted sl sh j0 j1 Z m := of_decide_eq_true h
  have hab : (j0:ℝ)/16777216≤(j1:ℝ)/16777216 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc.2.2.1) (by norm_num)
  have hq (v : ℝ) (hv : v∈Icc ((j0:ℝ)/16777216) ((j1:ℝ)/16777216)) : 0<1-(capZ s v)^2 := by
    have hm := checkCapCell_radial_sound sl sh j0 j1 Z m h s hsl hsh v hv.1 hv.2
    exact Real.sqrt_pos.mp (hm.1.trans_le hm.2)
  have hf : ContDiffOn ℝ 2 (capRadiusReal s) (Icc ((j0:ℝ)/16777216) ((j1:ℝ)/16777216)) := by
    unfold capRadiusReal
    apply ContDiffOn.sqrt
    · have hp : ContDiff ℝ 2 (fun v => 1-(capZ s v)^2) := by unfold capZ; fun_prop
      exact hp.contDiffOn
    · intro v hv
      exact (hq v hv).ne'
  have hmid : (((j0:ℝ)/16777216+(j1:ℝ)/16777216)/2)∈Icc ((j0:ℝ)/16777216) ((j1:ℝ)/16777216) := ⟨by linarith,by linarith⟩
  exact curvature_midpoint_integral_error _ _ _ _ _ hab hf
    (capRadiusReal_hasDerivAt _ _ (hq _ hmid))
    (fun v hv => checkedCapCell_curvature sl sh j0 j1 Z m h s v hs0 hs1 hsl hsh hv.1 hv.2)

end MtlxSpec.Certified
