import MtlxSpec.VndfSlopeJacobian

/-!
# Two-dimensional derivative of the real VNDF slope sampler
SPEC: MaterialX.PBRSpec.md L319-350
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem vndfSlope_differentiableAt (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) (u,v) := by
  let s := vndfStretchedView ax ay view
  have hz := capHeight_interior s (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) v hv0 hv1
  have hrad : 0<1-(capZ (s 2) v)^2 := by nlinarith
  have hd : capZ (s 2) v+s 2≠0 := (vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1).ne'
  have hzf : DifferentiableAt ℝ (fun p : ℝ × ℝ => capZ (s 2) p.2) (u,v) := by unfold capZ;fun_prop
  have hrf := ((differentiableAt_const (c := (1:ℝ))).sub (hzf.pow 2)).sqrt hrad.ne'
  have hphi : DifferentiableAt ℝ (fun p : ℝ × ℝ => 2*π*p.1) (u,v) := by fun_prop
  change DifferentiableAt ℝ (fun p : ℝ × ℝ =>
    (ax*(sqrt (1-(capZ (s 2) p.2)^2)*cos (2*π*p.1)+s 0)/(capZ (s 2) p.2+s 2),
     ay*(sqrt (1-(capZ (s 2) p.2)^2)*sin (2*π*p.1)+s 1)/(capZ (s 2) p.2+s 2))) (u,v)
  have hx := ((hrf.mul hphi.cos).add_const (s 0)).const_mul ax
  have hy := ((hrf.mul hphi.sin).add_const (s 1)).const_mul ay
  have hi := (hzf.add_const (s 2)).inv hd
  simpa [div_eq_mul_inv] using (hx.mul hi).prodMk (hy.mul hi)

noncomputable def slopeDerivative (ax ay : ℝ) (view : Vec) (u v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(slopeUTangent ax ay view u v).1,(slopeVTangent ax ay view u v).1;
       (slopeUTangent ax ay view u v).2,(slopeVTangent ax ay view u v).2]).toContinuousLinearMap

theorem slopeDerivative_apply (ax ay : ℝ) (view : Vec) (u v : ℝ) (p : ℝ × ℝ) :
    slopeDerivative ax ay view u v p=
      p.1 • slopeUTangent ax ay view u v+p.2 • slopeVTangent ax ay view u v := by
  unfold slopeDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [mul_comm]

theorem vndfSlope_hasFDerivAt (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    HasFDerivAt (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2)
      (slopeDerivative ax ay view u v) (u,v) := by
  have hf := (vndfSlope_differentiableAt ax ay view hv u v hv0 hv1).hasFDerivAt
  have hu := hf.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  have hw := hf.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  have he1 := (vndfSlope_u_deriv ax ay view hv u v hv0.le hv1).unique hu
  have he2 := (vndfSlope_v_deriv ax ay view hv u v hv0 hv1).unique hw
  convert hf using 1
  apply ContinuousLinearMap.ext
  intro p
  rw [slopeDerivative_apply,he1,he2]
  have hp : p=p.1 • ((1,0):ℝ × ℝ)+p.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
  symm
  calc
    _ = (fderiv ℝ (fun p : ℝ × ℝ => vndfSlope ax ay view p.1 p.2) (u,v)) (p.1 • (1,0)+p.2 • (0,1)) := congrArg _ hp
    _ = _ := by rw [map_add,map_smul,map_smul]

theorem slopeDerivative_det (ax ay : ℝ) (view : Vec) (u v : ℝ) :
    (slopeDerivative ax ay view u v).det=
      slopeDet (slopeUTangent ax ay view u v) (slopeVTangent ax ay view u v) := by
  simp [slopeDerivative,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of,slopeDet,mul_comm]


theorem slopeDerivative_density (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) (vndfSlope ax ay view u v)*
      |(slopeDerivative ax ay view u v).det|=1 := by
  rw [slopeDerivative_det]
  exact vndfSlope_density_det ax ay view hax hay hv u v hv0 hv1

theorem slopeDerivative_det_ne_zero (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) : (slopeDerivative ax ay view u v).det≠0 := by
  intro he
  have h := slopeDerivative_density ax ay view hax hay hv u v hv0 hv1
  rw [he,abs_zero,mul_zero] at h
  exact zero_ne_one h

end MtlxSpec.Transport
