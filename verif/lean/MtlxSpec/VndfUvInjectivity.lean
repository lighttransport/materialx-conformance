import MtlxSpec.VndfSlopeDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Injectivity of the real VNDF UV map off its pole
SPEC: MaterialX.PBRSpec.md L319-350
The half-open azimuth interval contains one representative per periodic angle;
strictly interior height removes the cap pole.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem capPhase_injective (u w : ℝ) (hu : u∈Set.Ico 0 1) (hw : w∈Set.Ico 0 1)
    (hc : cos (2*π*u)=cos (2*π*w)) (hs : sin (2*π*u)=sin (2*π*w)) : u=w := by
  have he : Circle.exp (2*π*u)=Circle.exp (2*π*w) := by
    apply Subtype.ext
    apply Complex.ext
    · simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re] using hc
    · simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im] using hs
  have hu' : 2*π*u∈Set.Ico 0 (2*π) := ⟨mul_nonneg (by positivity) hu.1,by simpa using (mul_lt_mul_of_pos_left hu.2 (by positivity : (0:ℝ)<2*π))⟩
  have hw' : 2*π*w∈Set.Ico 0 (2*π) := ⟨mul_nonneg (by positivity) hw.1,by simpa using (mul_lt_mul_of_pos_left hw.2 (by positivity : (0:ℝ)<2*π))⟩
  have h := Circle.exp_injOn_Ico (a:=0) (b:=2*π) (by linarith) hu' hw' he
  exact mul_left_cancel₀ (by positivity : (2*π:ℝ)≠0) h

theorem capSample_injOn (view : Vec) (hv : dot view view=1) (hz : 0<view 2) :
    Set.InjOn (fun p : ℝ × ℝ => capSample view p.1 p.2)
      (Set.Ico 0 1 ×ˢ Set.Ioo 0 1) := by
  intro p hp q hq he
  have hheight : capZ (view 2) p.2=capZ (view 2) q.2 := by
    simpa [capSample,capPoint] using congrArg (fun h : Vec => h 2) he
  have hvv : p.2=q.2 := by
    rw [capZ_eq,capZ_eq] at hheight
    nlinarith
  have hzrange := capHeight_interior view hv hz p.2 hp.2.1 hp.2.2
  have hrad : 0<sqrt (1-(capZ (view 2) p.2)^2) := Real.sqrt_pos.mpr (by nlinarith [hzrange.1,hzrange.2])
  have hc : cos (2*π*p.1)=cos (2*π*q.1) := by
    have h := congrArg (fun h : Vec => h 0) he
    simp only [capSample,capPoint,Matrix.cons_val_zero] at h
    rw [← hvv] at h
    exact mul_left_cancel₀ hrad.ne' h
  have hs : sin (2*π*p.1)=sin (2*π*q.1) := by
    have h := congrArg (fun h : Vec => h 1) he
    simp [capSample,capPoint] at h
    rw [← hvv] at h
    exact mul_left_cancel₀ hrad.ne' h
  exact Prod.ext (capPhase_injective p.1 q.1 hp.1 hq.1 hc hs) hvv

theorem vndfSlope_injOn (ax ay : ℝ) (view : Vec) (hax : ax≠0) (hay : ay≠0) (hv : 0<view 2) :
    Set.InjOn (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2)
      (Set.Ico 0 1 ×ˢ Set.Ioo 0 1) := by
  intro p hp q hq he
  change vndfSlope ax ay view p.1 p.2=vndfSlope ax ay view q.1 q.2 at he
  have heq : stretchedCapSlope ax ay (vndfStretchedView ax ay view)
      (capSample (vndfStretchedView ax ay view) p.1 p.2)=
      stretchedCapSlope ax ay (vndfStretchedView ax ay view)
      (capSample (vndfStretchedView ax ay view) q.1 q.2) := by
    rw [vndfSlope_eq_actual ax ay view hv p.1 p.2 hp.2.1.le hp.2.2,
      vndfSlope_eq_actual ax ay view hv q.1 q.2 hq.2.1.le hq.2.2,
      anisotropicSampler_slope_coordinates ax ay view p.1 p.2 hv hp.2.1.le hp.2.2,
      anisotropicSampler_slope_coordinates ax ay view q.1 q.2 hv hq.2.1.le hq.2.2] at he
    exact he
  have hu := stretchedView_unit ax ay view hv
  have hz := stretchedView_z_pos ax ay view hv
  have hc := stretchedCapSlope_injOn ax ay (vndfStretchedView ax ay view) hax hay hu
    (capSample_mem _ hu hz p.1 p.2 hp.2.1.le hp.2.2)
    (capSample_mem _ hu hz q.1 q.2 hq.2.1.le hq.2.2) heq
  exact capSample_injOn _ hu hz hp hq hc

end MtlxSpec.Transport
