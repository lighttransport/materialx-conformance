import MtlxSpec.VndfAnisotropicMap

/-!
# Area derivative of normalized anisotropic stretching
SPEC: MaterialX.PBRSpec.md L319-350
Derives the normalized-linear sphere Jacobian from actual chart derivatives.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def detThree (v x y : Vec) : ℝ :=
  v 0*(x 1*y 2-x 2*y 1)-v 1*(x 0*y 2-x 2*y 0)+v 2*(x 0*y 1-x 1*y 0)

noncomputable def normalizationDifferential (v x : Vec) : Vec :=
  let l := sqrt (dot v v)
  fun i => x i/l-v i*dot v x/l^3

theorem detThree_sq_gram (v x y : Vec) :
    (detThree v x y)^2=dot v v*(dot x x*dot y y-(dot x y)^2)-
      dot x x*(dot v y)^2-dot y y*(dot v x)^2+2*dot x y*dot v x*dot v y := by
  unfold detThree dot;ring

theorem normalizationDifferential_dot (v x y : Vec) (hv : 0<dot v v) :
    dot (normalizationDifferential v x) (normalizationDifferential v y)=
      dot x y/(sqrt (dot v v))^2-dot v x*dot v y/(sqrt (dot v v))^4 := by
  let l := sqrt (dot v v)
  have hl : 0<l := Real.sqrt_pos.mpr hv
  have hs : l^2=dot v v := Real.sq_sqrt hv.le
  have he : dot (normalizationDifferential v x) (normalizationDifferential v y)=
      dot x y/l^2-2*dot v x*dot v y/l^4+dot v v*dot v x*dot v y/l^6 := by
    change dot (fun i => x i/l-v i*dot v x/l^3) (fun i => y i/l-v i*dot v y/l^3)=_
    unfold dot;ring
  rw [he,← hs,Real.sqrt_sq hl.le]
  change dot x y/l^2-2*dot v x*dot v y/l^4+l^2*dot v x*dot v y/l^6=
    dot x y/l^2-dot v x*dot v y/l^4
  field_simp [hl.ne']
  ring

theorem normalizationDifferential_gram (v x y : Vec) (hv : 0<dot v v) :
    tangentGram (normalizationDifferential v x) (normalizationDifferential v y)=
      (detThree v x y)^2/(sqrt (dot v v))^6 := by
  let l := sqrt (dot v v)
  have hl : 0<l := Real.sqrt_pos.mpr hv
  have hs : l^2=dot v v := Real.sq_sqrt hv.le
  rw [tangentGram,normalizationDifferential_dot v x x hv,normalizationDifferential_dot v y y hv,
    normalizationDifferential_dot v x y hv,detThree_sq_gram,← hs,Real.sqrt_sq hl.le]
  change (dot x x/l^2-dot v x*dot v x/l^4)*(dot y y/l^2-dot v y*dot v y/l^4)-
    (dot x y/l^2-dot v x*dot v y/l^4)^2=
    (l^2*(dot x x*dot y y-(dot x y)^2)-dot x x*(dot v y)^2-dot y y*(dot v x)^2+2*dot x y*dot v x*dot v y)/l^6
  field_simp [hl.ne']
  ring

theorem detThree_anisoAxes (ax ay : ℝ) (v x y : Vec) :
    detThree (anisoAxes ax ay v) (anisoAxes ax ay x) (anisoAxes ax ay y)=ax*ay*detThree v x y := by
  simp [detThree,anisoAxes];ring

theorem detThree_frame_sq (h x y : Vec) (hh : dot h h=1) (hx : dot x x=1) (hy : dot y y=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) : (detThree h x y)^2=1 := by
  rw [detThree_sq_gram]
  simp [hh,hx,hy,hxy,dot_comm h x,dot_comm h y,hxh,hyh]

theorem anisoNormalized_area (ax ay : ℝ) (h x y : Vec) (hax : 0<ax) (hay : 0<ay) (hz : 0<h 2)
    (hh : dot h h=1) (hx : dot x x=1) (hy : dot y y=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) :
    sqrt (tangentGram (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay x))
      (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay y)))=
      ax*ay/(sqrt (dot (anisoAxes ax ay h) (anisoAxes ax ay h)))^3 := by
  have hq := dot_self_pos_of_z (anisoAxes ax ay h) (by simpa using hz)
  have hl := Real.sqrt_pos.mpr hq
  have hg := normalizationDifferential_gram (anisoAxes ax ay h) (anisoAxes ax ay x) (anisoAxes ax ay y) hq
  have hd := detThree_frame_sq h x y hh hx hy hxy hxh hyh
  rw [detThree_anisoAxes] at hg
  have he : tangentGram (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay x))
      (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay y))=
      (ax*ay/(sqrt (dot (anisoAxes ax ay h) (anisoAxes ax ay h)))^3)^2 := by
    rw [hg,mul_pow,mul_pow,hd]
    field_simp
  rw [he,Real.sqrt_sq (by positivity)]

theorem normalizedReal_curve_deriv (f : ℝ → Vec) (e : Vec) (t : ℝ)
    (hf : HasDerivAt f e t) (hq : 0<dot (f t) (f t)) :
    HasDerivAt (fun s => normalizedReal (f s)) (normalizationDifferential (f t) e) t := by
  let l := sqrt (dot (f t) (f t))
  have hl : 0<l := Real.sqrt_pos.mpr hq
  have h0 := hasDerivAt_pi.mp hf (0:Fin 3)
  have h1 := hasDerivAt_pi.mp hf (1:Fin 3)
  have h2 := hasDerivAt_pi.mp hf (2:Fin 3)
  have hd : HasDerivAt (fun s => dot (f s) (f s)) (2*dot (f t) e) t := by
    have hh := ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
    convert hh using 1
    · rfl
    · unfold dot;ring
  have hr : HasDerivAt (fun s => sqrt (dot (f s) (f s))) (dot (f t) e/l) t := by
    have hh := hd.sqrt hq.ne'
    convert hh using 1
    change dot (f t) e/l=2*dot (f t) e/(2*l)
    field_simp
  apply hasDerivAt_pi.mpr
  intro i
  have hi := (hasDerivAt_pi.mp hf i).div hr hl.ne'
  convert hi using 1
  · rfl
  · change e i/l-f t i*dot (f t) e/l^3=(e i*l-f t i*(dot (f t) e/l))/l^2
    field_simp

theorem anisoAxes_curve_deriv (ax ay : ℝ) (f : ℝ → Vec) (e : Vec) (t : ℝ) (hf : HasDerivAt f e t) :
    HasDerivAt (fun s => anisoAxes ax ay (f s)) (anisoAxes ax ay e) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [anisoAxes] using (hasDerivAt_pi.mp hf (0:Fin 3)).const_mul ax
  · simpa [anisoAxes] using (hasDerivAt_pi.mp hf (1:Fin 3)).const_mul ay
  · convert hasDerivAt_pi.mp hf (2:Fin 3) using 1 <;> rfl

theorem anisoNormalized_sphereChart_deriv (ax ay : ℝ) (h tangent : Vec) (hz : 0<h 2) :
    HasDerivAt (fun t => normalizedReal (anisoAxes ax ay (sphereTangentChart h tangent t)))
      (normalizationDifferential (anisoAxes ax ay h) (anisoAxes ax ay tangent)) 0 := by
  have ht := anisoAxes_curve_deriv ax ay _ tangent 0 (sphereTangentChart_deriv h tangent)
  have hq : 0<dot (anisoAxes ax ay (sphereTangentChart h tangent 0)) (anisoAxes ax ay (sphereTangentChart h tangent 0)) := by
    rw [sphereTangentChart_zero]
    exact dot_self_pos_of_z _ (by simpa using hz)
  have hd := normalizedReal_curve_deriv _ _ 0 ht hq
  simpa only [sphereTangentChart_zero] using hd

end MtlxSpec.Transport
