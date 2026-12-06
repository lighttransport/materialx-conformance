import MtlxSpec.VndfDensityTransport

/-!
# Local density of the complete real anisotropic VNDF map
SPEC: MaterialX.PBRSpec.md L319-350
Uses actual uniform-coordinate derivatives, not an assumed composition area.
The global measure identity and finite-word transfer remain separate.
-/
namespace MtlxSpec.Transport
open Real Filter
open scoped Topology
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def vndfStretchedView (ax ay : ℝ) (view : Vec) : Vec := normalizedReal (anisoAxes ax ay view)
noncomputable def vndfCapRaw (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  capRaw (vndfStretchedView ax ay view) (capSample (vndfStretchedView ax ay view) u v)
noncomputable def vndfUnclamped (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  normalizedReal (anisoAxes ax ay (vndfCapRaw ax ay view u v))
noncomputable def vndfUTangent (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  normalizationDifferential (anisoAxes ax ay (vndfCapRaw ax ay view u v))
    (anisoAxes ax ay (capUTangent (vndfStretchedView ax ay view) u v))
noncomputable def vndfVTangent (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  normalizationDifferential (anisoAxes ax ay (vndfCapRaw ax ay view u v))
    (anisoAxes ax ay (capVTangent (vndfStretchedView ax ay view) u v))

theorem vndfCapRaw_z_pos (ax ay : ℝ) (view : Vec) (hv : 0<view 2) (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    0<vndfCapRaw ax ay view u v 2 := by
  have hs := capSample_mem _ (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) u v hv0 hv1
  change 0<capSample (vndfStretchedView ax ay view) u v 2+vndfStretchedView ax ay view 2
  have hz : -vndfStretchedView ax ay view 2<capSample (vndfStretchedView ax ay view) u v 2 := hs.2
  linarith

theorem vndf_clamp_eq (ax ay : ℝ) (view : Vec) (hv : 0<view 2) (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    anisotropicCapHalf ax ay view u v=vndfUnclamped ax ay view u v := by
  unfold anisotropicCapHalf
  rw [anisotropicCapRaw_clamp_inactive ax ay view hv u v hv0 hv1]
  rfl

theorem capHeight_interior (view : Vec) (hu : dot view view=1) (hz : 0<view 2) (v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    -1<capZ (view 2) v ∧ capZ (view 2) v<1 := by
  have hb := capZ_bounds (view 2) v hz (view_z_le_one view hu) hv0.le hv1
  have hp : 0<(1+view 2)*v := mul_pos (by linarith) hv0
  constructor
  · linarith [view_z_le_one view hu]
  · rw [capZ_eq];linarith

theorem vndf_u_deriv (ax ay : ℝ) (view : Vec) (hv : 0<view 2) (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    HasDerivAt (fun t => anisotropicCapHalf ax ay view t v) (vndfUTangent ax ay view u v) u := by
  let s := vndfStretchedView ax ay view
  have ht := anisoAxes_curve_deriv ax ay _ _ u ((capSample_u_deriv s u v).add_const s)
  have hq : 0<dot (anisoAxes ax ay (capSample s u v+s)) (anisoAxes ax ay (capSample s u v+s)) :=
    dot_self_pos_of_z _ (by simpa [vndfCapRaw,capRaw,s] using vndfCapRaw_z_pos ax ay view hv u v hv0 hv1)
  have hd := normalizedReal_curve_deriv _ _ u ht hq
  have hd' : HasDerivAt (fun t => vndfUnclamped ax ay view t v) (vndfUTangent ax ay view u v) u := by
    convert hd using 1 <;> rfl
  have heq : (fun t => anisotropicCapHalf ax ay view t v)=(fun t => vndfUnclamped ax ay view t v) := by
    funext t;exact vndf_clamp_eq ax ay view hv t v hv0 hv1
  rw [heq]
  exact hd'

theorem vndf_v_deriv (ax ay : ℝ) (view : Vec) (hv : 0<view 2) (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    HasDerivAt (fun t => anisotropicCapHalf ax ay view u t) (vndfVTangent ax ay view u v) v := by
  let s := vndfStretchedView ax ay view
  have hz := capHeight_interior s (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) v hv0 hv1
  have ht := anisoAxes_curve_deriv ax ay _ _ v ((capSample_v_deriv s u v hz.1 hz.2).add_const s)
  have hq : 0<dot (anisoAxes ax ay (capSample s u v+s)) (anisoAxes ax ay (capSample s u v+s)) :=
    dot_self_pos_of_z _ (by simpa [vndfCapRaw,capRaw,s] using vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1)
  have hd := normalizedReal_curve_deriv _ _ v ht hq
  have hd' : HasDerivAt (fun t => vndfUnclamped ax ay view u t) (vndfVTangent ax ay view u v) v := by
    convert hd using 1 <;> rfl
  have heq : (fun t => anisotropicCapHalf ax ay view u t)=ᶠ[𝓝 v] (fun t => vndfUnclamped ax ay view u t) := by
    filter_upwards [Ioo_mem_nhds hv0 hv1] with t ht
    exact vndf_clamp_eq ax ay view hv u t ht.1.le ht.2
  exact hd'.congr_of_eventuallyEq heq

theorem detThree_scale_xy (w x y : Vec) (a b : ℝ) :
    detThree w (fun i => a*x i) (fun i => b*y i)=a*b*detThree w x y := by
  unfold detThree;ring

theorem detThree_capTangents (w : Vec) (phi z : ℝ) (hz : -1<z) (hz1 : z<1) :
    detThree w (capAzimuthTangent phi z) (capHeightTangent phi z)=dot w (capPoint phi z) := by
  let r := sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  calc
    _ = w 0*r*cos phi+w 1*r*sin phi+w 2*z*((sin phi)^2+(cos phi)^2) := by
      change detThree w (![-r*sin phi,r*cos phi,0]) (![-z/r*cos phi,-z/r*sin phi,1])=_
      unfold detThree
      dsimp
      field_simp
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq];change _=w 0*(r*cos phi)+w 1*(r*sin phi)+w 2*z;ring

theorem detThree_capUV (w view : Vec) (u v : ℝ) (hz : -1<capZ (view 2) v) (hz1 : capZ (view 2) v<1) :
    detThree w (capUTangent view u v) (capVTangent view u v)=
      (-(2*π*(1+view 2)))*dot w (capSample view u v) := by
  unfold capUTangent capVTangent
  rw [detThree_scale_xy,detThree_capTangents _ _ _ hz hz1]
  unfold capSample
  ring

theorem vndf_cap_dot_pos (ax ay : ℝ) (view : Vec) (hv : 0<view 2) (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    0<dot (vndfCapRaw ax ay view u v) (capSample (vndfStretchedView ax ay view) u v) := by
  let s := vndfStretchedView ax ay view
  let c := capSample s u v
  have hs := stretchedView_unit ax ay view hv
  have hc := capSample_mem s hs (stretchedView_z_pos ax ay view hv) u v hv0 hv1
  have hq := capRaw_norm s c hs hc.1
  have hp := capRaw_norm_pos s c hc.2
  have he : dot (capRaw s c) c=dot c c+dot s c := by unfold capRaw dot;ring
  change 0<dot (capRaw s c) c
  rw [he,hc.1]
  linarith

theorem vndf_uv_area (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    sqrt (tangentGram (vndfUTangent ax ay view u v) (vndfVTangent ax ay view u v))=
      2*π*(1+vndfStretchedView ax ay view 2)*ax*ay*
      dot (vndfCapRaw ax ay view u v) (capSample (vndfStretchedView ax ay view) u v)/
      (sqrt (dot (anisoAxes ax ay (vndfCapRaw ax ay view u v)) (anisoAxes ax ay (vndfCapRaw ax ay view u v))))^3 := by
  let s := vndfStretchedView ax ay view
  let c := capSample s u v
  let r := vndfCapRaw ax ay view u v
  let l := sqrt (dot (anisoAxes ax ay r) (anisoAxes ax ay r))
  have hs := stretchedView_unit ax ay view hv
  have hsz : 0<s 2 := stretchedView_z_pos ax ay view hv
  have hz := capHeight_interior s hs hsz v hv0 hv1
  have hq := dot_self_pos_of_z (anisoAxes ax ay r) (by simpa [r] using vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1)
  have hl : 0<l := Real.sqrt_pos.mpr hq
  have hd : 0<dot r c := vndf_cap_dot_pos ax ay view hv u v hv0.le hv1
  have hg := normalizationDifferential_gram (anisoAxes ax ay r) (anisoAxes ax ay (capUTangent s u v)) (anisoAxes ax ay (capVTangent s u v)) hq
  rw [detThree_anisoAxes,detThree_capUV _ _ _ _ hz.1 hz.2] at hg
  have he : tangentGram (vndfUTangent ax ay view u v) (vndfVTangent ax ay view u v)=
      (2*π*(1+s 2)*ax*ay*dot r c/l^3)^2 := by
    change tangentGram (normalizationDifferential (anisoAxes ax ay r) (anisoAxes ax ay (capUTangent s u v)))
      (normalizationDifferential (anisoAxes ax ay r) (anisoAxes ax ay (capVTangent s u v)))=_
    rw [hg]
    change (ax*ay*(-(2*π*(1+s 2))*dot r c))^2/l^6=(2*π*(1+s 2)*ax*ay*dot r c/l^3)^2
    field_simp
  rw [he,Real.sqrt_sq (by positivity)]

theorem vndf_density_area (ax ay : ℝ) (view : Vec) (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0<v) (hv1 : v<1) :
    anisotropicVisibleHalfDensity ax ay view (anisotropicCapHalf ax ay view u v)*
      sqrt (tangentGram (vndfUTangent ax ay view u v) (vndfVTangent ax ay view u v))=1 := by
  let s := vndfStretchedView ax ay view
  let c := capSample s u v
  let r := vndfCapRaw ax ay view u v
  let av := anisoAxes ax ay view
  let ar := anisoAxes ax ay r
  let l := sqrt (dot av av)
  let n := sqrt (dot ar ar)
  let d := dot r c
  let h := normalizedReal ar
  have hl : 0<l := Real.sqrt_pos.mpr (dot_self_pos_of_z av (by simpa [av] using hv))
  have hn : 0<n := Real.sqrt_pos.mpr (dot_self_pos_of_z ar (by simpa [ar,r] using vndfCapRaw_z_pos ax ay view hv u v hv0.le hv1))
  have hd : 0<d := vndf_cap_dot_pos ax ay view hv u v hv0.le hv1
  have hs : dot s s=1 := stretchedView_unit ax ay view hv
  have hsz : 0<s 2 := stretchedView_z_pos ax ay view hv
  have hc : dot c c=1 := (capSample_mem s hs hsz u v hv0.le hv1).1
  have hrc : d=1+dot s c := by
    have he : dot (capRaw s c) c=dot c c+dot s c := by unfold dot capRaw;ring
    change dot (capRaw s c) c=1+dot s c
    rw [he,hc]
  have hsr : dot s r=d := by
    have he : dot s (capRaw s c)=dot s c+dot s s := by unfold dot capRaw;ring
    change dot s (capRaw s c)=d
    rw [he,hs,hrc]
    ring
  have hq : dot r r=2*d := by
    change dot (capRaw s c) (capRaw s c)=2*d
    rw [capRaw_norm s c hs hc,hrc]
  have hi : dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h)=2*d/n^2 := by
    rw [inverseAnisoAxes_normalized ax ay r hax.ne' hay.ne']
    calc
      _ = dot r r/n^2 := by
        change (r 0/n)*(r 0/n)+(r 1/n)*(r 1/n)+(r 2/n)*(r 2/n)=(r 0*r 0+r 1*r 1+r 2*r 2)/n^2
        ring
      _ = _ := by rw [hq]
  have hscale : dot av r=l*d := by
    have he := dot_normalizedReal_left av r
    change dot s r=dot av r/l at he
    rw [hsr] at he
    have he' := (eq_div_iff hl.ne').1 he
    nlinarith
  have hdot : dot view h=l*d/n := by
    change dot view (normalizedReal ar)=l*d/n
    rw [dot_normalizedReal_right]
    change dot view (anisoAxes ax ay r)/n=l*d/n
    rw [anisoAxes_adjoint,hscale]
  have hdp : 0<dot view h := by rw [hdot];exact div_pos (mul_pos hl hd) hn
  have harea : MtlxSpec.anisotropicVisibleArea ax ay (view 0) (view 1) (view 2)=(view 2+l)/2 := axesVisibleArea ax ay view
  have hsz' : s 2=view 2/l := rfl
  have hmap : anisotropicCapHalf ax ay view u v=h := vndf_clamp_eq ax ay view hv u v hv0.le hv1
  rw [hmap,vndf_uv_area ax ay view hax hay hv u v hv0 hv1]
  change anisotropicVisibleHalfDensity ax ay view h*(2*π*(1+s 2)*ax*ay*d/n^3)=1
  unfold anisotropicVisibleHalfDensity
  rw [hi,max_eq_right hdp.le,hdot,harea,hsz']
  have hsum : 0<view 2+l := add_pos hv hl
  field_simp
  ring

end MtlxSpec.Transport
