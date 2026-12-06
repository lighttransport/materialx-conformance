import MtlxSpec.VndfSlopeCoordinates

/-!
# Differential of the real VNDF slope map
SPEC: MaterialX.PBRSpec.md L319-350
Actual quotient derivatives and their signed two-dimensional determinant.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def scaledRawSlope (ax ay : ℝ) (r : Vec) : ℝ × ℝ :=
  (ax*r 0/r 2,ay*r 1/r 2)
noncomputable def slopeDifferential (ax ay : ℝ) (r e : Vec) : ℝ × ℝ :=
  (ax*(e 0*r 2-r 0*e 2)/(r 2)^2,ay*(e 1*r 2-r 1*e 2)/(r 2)^2)
noncomputable def slopeDet (x y : ℝ × ℝ) : ℝ := x.1*y.2-x.2*y.1

theorem scaledRawSlope_curve_deriv (ax ay : ℝ) (f : ℝ → Vec) (e : Vec) (t : ℝ)
    (hf : HasDerivAt f e t) (hz : f t 2≠0) :
    HasDerivAt (fun s => scaledRawSlope ax ay (f s)) (slopeDifferential ax ay (f t) e) t := by
  have hx := ((hasDerivAt_pi.mp hf (0:Fin 3)).const_mul ax).div (hasDerivAt_pi.mp hf (2:Fin 3)) hz
  have hy := ((hasDerivAt_pi.mp hf (1:Fin 3)).const_mul ay).div (hasDerivAt_pi.mp hf (2:Fin 3)) hz
  convert hx.prodMk hy using 1 <;> simp only [scaledRawSlope,slopeDifferential] <;> congr 1 <;> ring

theorem slopeDifferential_det (ax ay : ℝ) (r x y : Vec) (hz : r 2≠0) :
    slopeDet (slopeDifferential ax ay r x) (slopeDifferential ax ay r y)=
      ax*ay*detThree r x y/(r 2)^3 := by
  unfold slopeDet slopeDifferential detThree
  field_simp
  ring

noncomputable def vndfSlope (ax ay : ℝ) (view : Vec) (u v : ℝ) : ℝ × ℝ :=
  scaledRawSlope ax ay (vndfCapRaw ax ay view u v)
noncomputable def slopeUTangent (ax ay : ℝ) (view : Vec) (u v : ℝ) : ℝ × ℝ :=
  slopeDifferential ax ay (vndfCapRaw ax ay view u v) (capUTangent (vndfStretchedView ax ay view) u v)
noncomputable def slopeVTangent (ax ay : ℝ) (view : Vec) (u v : ℝ) : ℝ × ℝ :=
  slopeDifferential ax ay (vndfCapRaw ax ay view u v) (capVTangent (vndfStretchedView ax ay view) u v)

theorem vndfSlope_u_deriv (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    HasDerivAt (fun t => vndfSlope ax ay view t v) (slopeUTangent ax ay view u v) u := by
  exact scaledRawSlope_curve_deriv ax ay _ _ u
    ((capSample_u_deriv (vndfStretchedView ax ay view) u v).add_const _)
    (vndfCapRaw_z_pos ax ay view hv u v hv0 hv1).ne'

theorem vndfSlope_v_deriv (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    HasDerivAt (fun t => vndfSlope ax ay view u t) (slopeVTangent ax ay view u v) v := by
  have hz := capHeight_interior _ (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) v hv0 hv1
  exact scaledRawSlope_curve_deriv ax ay _ _ v
    ((capSample_v_deriv (vndfStretchedView ax ay view) u v hz.1 hz.2).add_const _)
    (vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1).ne'

theorem vndfSlope_det (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    slopeDet (slopeUTangent ax ay view u v) (slopeVTangent ax ay view u v)=
      -(2*π*(1+vndfStretchedView ax ay view 2)*ax*ay*
        dot (vndfCapRaw ax ay view u v) (capSample (vndfStretchedView ax ay view) u v)/
        (vndfCapRaw ax ay view u v 2)^3) := by
  have hz := capHeight_interior _ (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) v hv0 hv1
  unfold slopeUTangent slopeVTangent
  rw [slopeDifferential_det ax ay _ _ _ (vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1).ne',
    detThree_capUV (vndfCapRaw ax ay view u v) (vndfStretchedView ax ay view) u v hz.1 hz.2]
  ring


theorem vndfSlope_eq_actual (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    vndfSlope ax ay view u v=halfSlope (anisotropicCapHalf ax ay view u v) := by
  rw [anisotropicSampler_slope_coordinates ax ay view u v hv hv0 hv1]
  unfold stretchedCapSlope
  change scaledRawSlope ax ay (vndfCapRaw ax ay view u v)=
    (ax*(halfSlope (normalizedReal (vndfCapRaw ax ay view u v))).1,
     ay*(halfSlope (normalizedReal (vndfCapRaw ax ay view u v))).2)
  rw [halfSlope_normalized _ (vndfCapRaw_z_pos ax ay view hv u v hv0 hv1)]
  simp [scaledRawSlope,halfSlope,mul_div_assoc]

theorem vndfSlope_abs_det (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    |slopeDet (slopeUTangent ax ay view u v) (slopeVTangent ax ay view u v)|=
      2*π*(1+vndfStretchedView ax ay view 2)*ax*ay*
        dot (vndfCapRaw ax ay view u v) (capSample (vndfStretchedView ax ay view) u v)/
        (vndfCapRaw ax ay view u v 2)^3 := by
  rw [vndfSlope_det ax ay view hv u v hv0 hv1,abs_neg,abs_of_pos]
  exact div_pos (mul_pos (by have hs : 0<vndfStretchedView ax ay view 2 := stretchedView_z_pos ax ay view hv;positivity)
    (vndf_cap_dot_pos ax ay view hv u v hv0.le hv1))
    (pow_pos (vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1) _)

theorem visibleSlopeDensity_chart (ax ay : ℝ) (view h : Vec)
    (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) (hz : 0<h 2) (hc : 0<dot view h) :
    MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) (halfSlope h)=
      anisotropicVisibleHalfDensity ax ay view h*(h 2)^3 := by
  have ha := MtlxSpec.anisotropicVisibleArea_pos ax ay (view 0) (view 1) (view 2) hv
  have hq := dot_self_pos_of_z (inverseAnisoAxes ax ay h) (by simpa [inverseAnisoAxes] using hz)
  have hp := (visibleSlope_iff view h hz).mp hc
  have he : 1+((halfSlope h).1/ax)^2+((halfSlope h).2/ay)^2=
      dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h)/(h 2)^2 := by
    simp [halfSlope,dot,inverseAnisoAxes]
    field_simp
    ring
  have hd : view 2+view 0*(halfSlope h).1+view 1*(halfSlope h).2=dot view h/h 2 := by
    rw [dot_eq_slope view h hz.ne']
    field_simp
  unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic anisotropicVisibleHalfDensity
  rw [max_eq_right hp.le,max_eq_right hc.le,he,hd]
  field_simp


theorem vndfSlope_density_det (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    MtlxSpec.anisotropicVisibleDensity ax ay (view 0) (view 1) (view 2) (vndfSlope ax ay view u v)*
      |slopeDet (slopeUTangent ax ay view u v) (slopeVTangent ax ay view u v)|=1 := by
  have hh := anisotropicCapHalf_visible ax ay view hv u v hv0.le hv1
  have hj : (anisotropicCapHalf ax ay view u v 2)^3*
      |slopeDet (slopeUTangent ax ay view u v) (slopeVTangent ax ay view u v)|=
      sqrt (tangentGram (vndfUTangent ax ay view u v) (vndfVTangent ax ay view u v)) := by
    rw [vndf_clamp_eq ax ay view hv u v hv0.le hv1,
      vndfSlope_abs_det ax ay view hax hay hv u v hv0 hv1,
      vndf_uv_area ax ay view hax hay hv u v hv0 hv1]
    have hz := vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1
    have hl := Real.sqrt_pos.mpr (dot_self_pos_of_z (anisoAxes ax ay (vndfCapRaw ax ay view u v)) (by simpa using hz))
    unfold vndfUnclamped normalizedReal
    simp only [anisoAxes_z]
    field_simp
  rw [vndfSlope_eq_actual ax ay view hv u v hv0.le hv1,
    visibleSlopeDensity_chart ax ay view _ hax hay hv hh.2.1 hh.2.2,
    mul_assoc,hj]
  exact vndf_density_area ax ay view hax hay hv u v hv0 hv1

end MtlxSpec.Transport
