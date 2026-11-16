import MtlxSpec.SphericalStretchArea

/-!
# Density transport through the real anisotropic cap map
SPEC: MaterialX.PBRSpec.md L319-350
Pointwise density/Jacobian identities. Global change of variables and finite
word-map error transfer are not inferred from these local identities alone.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def inverseAnisoAxes (ax ay : ℝ) (h : Vec) : Vec := ![h 0/ax,h 1/ay,h 2]
noncomputable def anisotropicVisibleHalfDensity (ax ay : ℝ) (view h : Vec) : ℝ :=
  max 0 (dot view h)/(π*ax*ay*(dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h))^2*
    MtlxSpec.anisotropicVisibleArea ax ay (view 0) (view 1) (view 2))
noncomputable def capReflectionPdf (ax ay : ℝ) (view h : Vec) : ℝ :=
  1/(2*(view 2+sqrt (dot (anisoAxes ax ay view) (anisoAxes ax ay view)))*π*ax*ay*
    (dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h))^2)

theorem axesVisibleArea (ax ay : ℝ) (view : Vec) :
    MtlxSpec.anisotropicVisibleArea ax ay (view 0) (view 1) (view 2)=
      (view 2+sqrt (dot (anisoAxes ax ay view) (anisoAxes ax ay view)))/2 := by
  have he : dot (anisoAxes ax ay view) (anisoAxes ax ay view)=
      (ax*view 0)^2+(ay*view 1)^2+(view 2)^2 := by simp [dot,anisoAxes,pow_two]
  unfold MtlxSpec.anisotropicVisibleArea
  rw [he]

theorem anisotropicVisibleHalfDensity_smith (ax ay : ℝ) (view h : Vec) (hv : 0<view 2) :
    anisotropicVisibleHalfDensity ax ay view h=
      (1/(π*ax*ay*(dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h))^2))*
      (1/(1+MtlxSpec.anisotropicSmithLambda ax ay (view 0) (view 1) (view 2)))*max 0 (dot view h)/(view 2) := by
  have hn := MtlxSpec.anisotropicSmithG1_normalizer ax ay (view 0) (view 1) (view 2) hv
  calc
    _ = (1/(π*ax*ay*(dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h))^2))*
        (MtlxSpec.anisotropicVisibleArea ax ay (view 0) (view 1) (view 2))⁻¹*max 0 (dot view h) := by
      unfold anisotropicVisibleHalfDensity;ring
    _ = _ := by rw [← hn];ring

theorem inverseAnisoAxes_normalized (ax ay : ℝ) (h : Vec) (hax : ax≠0) (hay : ay≠0) :
    inverseAnisoAxes ax ay (normalizedReal (anisoAxes ax ay h))=
      fun i => h i/sqrt (dot (anisoAxes ax ay h) (anisoAxes ax ay h)) := by
  let l := sqrt (dot (anisoAxes ax ay h) (anisoAxes ax ay h))
  funext i
  fin_cases i
  · change (ax*h 0/l)/ax=h 0/l
    field_simp
  · change (ay*h 1/l)/ay=h 1/l
    field_simp
  · rfl

theorem anisotropicDensity_stretch_pullback (ax ay : ℝ) (view h : Vec)
    (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) (hh : dot h h=1) (hz : 0<h 2)
    (hc : 0<dot (normalizedReal (anisoAxes ax ay view)) h) :
    anisotropicVisibleHalfDensity ax ay view (normalizedReal (anisoAxes ax ay h))*
      (ax*ay/(sqrt (dot (anisoAxes ax ay h) (anisoAxes ax ay h)))^3)=
      unitVisibleHalfDensity (normalizedReal (anisoAxes ax ay view)) h := by
  let av := anisoAxes ax ay view
  let ah := anisoAxes ax ay h
  let l := sqrt (dot av av)
  let n := sqrt (dot ah ah)
  let s := normalizedReal av
  let nh := normalizedReal ah
  have hl : 0<l := Real.sqrt_pos.mpr (dot_self_pos_of_z av (by simpa [av] using hv))
  have hn : 0<n := Real.sqrt_pos.mpr (dot_self_pos_of_z ah (by simpa [ah] using hz))
  have hq : dot (inverseAnisoAxes ax ay nh) (inverseAnisoAxes ax ay nh)=1/n^2 := by
    rw [inverseAnisoAxes_normalized ax ay h hax.ne' hay.ne']
    calc
      _ = dot h h/n^2 := by
        change (h 0/n)*(h 0/n)+(h 1/n)*(h 1/n)+(h 2/n)*(h 2/n)=
          (h 0*h 0+h 1*h 1+h 2*h 2)/n^2
        ring
      _ = _ := by rw [hh]
  have hdot : dot view nh=l*dot s h/n := by
    change dot view (normalizedReal ah)=l*dot (normalizedReal av) h/n
    rw [dot_normalizedReal_right,dot_normalizedReal_left,anisoAxes_adjoint]
    change dot av h/n=l*(dot av h/l)/n
    field_simp
  have hdotpos : 0<dot view nh := by rw [hdot];exact div_pos (mul_pos hl hc) hn
  have harea : MtlxSpec.anisotropicVisibleArea ax ay (view 0) (view 1) (view 2)=(view 2+l)/2 := axesVisibleArea ax ay view
  have hsz : s 2=view 2/l := rfl
  change anisotropicVisibleHalfDensity ax ay view nh*(ax*ay/n^3)=unitVisibleHalfDensity s h
  unfold anisotropicVisibleHalfDensity
  rw [hq,max_eq_right hdotpos.le,hdot,harea]
  rw [unitVisibleHalfDensity_cap_pullback s h (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) hc.le]
  unfold uniformCapDensity
  rw [hsz]
  have hsum : 0<view 2+l := add_pos hv hl
  field_simp
  ring

theorem anisotropicDensity_stretch_area (ax ay : ℝ) (view h x y : Vec)
    (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) (hh : dot h h=1) (hz : 0<h 2)
    (hx : dot x x=1) (hy : dot y y=1) (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0)
    (hc : 0<dot (normalizedReal (anisoAxes ax ay view)) h) :
    anisotropicVisibleHalfDensity ax ay view (normalizedReal (anisoAxes ax ay h))*
      sqrt (tangentGram (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay x))
        (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay y)))=
      unitVisibleHalfDensity (normalizedReal (anisoAxes ax ay view)) h := by
  rw [anisoNormalized_area ax ay h x y hax hay hz hh hx hy hxy hxh hyh]
  exact anisotropicDensity_stretch_pullback ax ay view h hax hay hv hh hz hc

theorem anisotropicDensity_reflection_pdf (ax ay : ℝ) (view h : Vec)
    (hax : 0<ax) (hay : 0<ay) (hv : 0<view 2) (hz : 0<h 2) (hc : 0<dot view h) :
    anisotropicVisibleHalfDensity ax ay view h/(4*dot view h)=capReflectionPdf ax ay view h := by
  have hq : 0<dot (inverseAnisoAxes ax ay h) (inverseAnisoAxes ax ay h) :=
    dot_self_pos_of_z _ (by simpa [inverseAnisoAxes] using hz)
  have hsum : 0<view 2+sqrt (dot (anisoAxes ax ay view) (anisoAxes ax ay view)) := by positivity
  unfold anisotropicVisibleHalfDensity capReflectionPdf
  rw [max_eq_right hc.le,axesVisibleArea]
  field_simp
  ring

end MtlxSpec.Transport
