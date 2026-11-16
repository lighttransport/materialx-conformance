import MtlxSpec.VndfSamplerDensity

/-!
# Positive-Z slope coordinates for global VNDF transport
SPEC: MaterialX.PBRSpec.md L319-350
Inverse chart laws; global measure transport remains a separate obligation.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable def halfSlope (h : Vec) : ℝ × ℝ := (h 0/h 2,h 1/h 2)
noncomputable def slopeHalf (q : ℝ × ℝ) : Vec := normalizedReal ![q.1,q.2,1]

theorem halfSlope_normalized (h : Vec) (hz : 0<h 2) :
    halfSlope (normalizedReal h)=halfSlope h := by
  have hn : sqrt (dot h h)≠0 := (Real.sqrt_pos.mpr (dot_self_pos_of_z h hz)).ne'
  apply Prod.ext <;> simp only [halfSlope,normalizedReal] <;> field_simp

theorem halfSlope_slopeHalf (q : ℝ × ℝ) : halfSlope (slopeHalf q)=q := by
  rw [slopeHalf,halfSlope_normalized _ (by simp)]
  simp [halfSlope]

theorem slopeHalf_halfSlope (h : Vec) (hh : dot h h=1) (hz : 0<h 2) :
    slopeHalf (halfSlope h)=h := by
  have hq : dot (![h 0/h 2,h 1/h 2,1] : Vec) ![h 0/h 2,h 1/h 2,1]=1/(h 2)^2 := by
    calc
      _ = dot h h/(h 2)^2 := by simp [dot];field_simp
      _ = _ := by rw [hh]
  funext i
  fin_cases i <;> simp [slopeHalf,halfSlope,normalizedReal,hq,Real.sqrt_sq_eq_abs,abs_of_pos hz] <;> field_simp

theorem halfSlope_injOn : Set.InjOn halfSlope {h : Vec | dot h h=1 ∧ 0<h 2} := by
  intro h hh k hk he
  rw [← slopeHalf_halfSlope h hh.1 hh.2,← slopeHalf_halfSlope k hk.1 hk.2,he]

theorem halfSlope_anisoNormalized (ax ay : ℝ) (h : Vec) (hz : 0<h 2) :
    halfSlope (normalizedReal (anisoAxes ax ay h))=
      (ax*(halfSlope h).1,ay*(halfSlope h).2) := by
  rw [halfSlope_normalized _ (by simpa using hz)]
  simp [halfSlope,anisoAxes,mul_div_assoc]

noncomputable def stretchedCapSlope (ax ay : ℝ) (view cap : Vec) : ℝ × ℝ :=
  (ax*(halfSlope (capHalf view cap)).1,ay*(halfSlope (capHalf view cap)).2)

theorem stretchedCapSlope_injOn (ax ay : ℝ) (view : Vec)
    (hax : ax≠0) (hay : ay≠0) (hv : dot view view=1) :
    Set.InjOn (stretchedCapSlope ax ay view) {c | capDomain view c} := by
  intro c hc d hd he
  have hp : halfSlope (capHalf view c)=halfSlope (capHalf view d) := by
    apply Prod.ext
    · have h := congrArg Prod.fst he
      exact mul_left_cancel₀ hax h
    · have h := congrArg Prod.snd he
      exact mul_left_cancel₀ hay h
  have hcv := capHalf_mem_visible view c hv hc
  have hdv := capHalf_mem_visible view d hv hd
  have hh := halfSlope_injOn ⟨hcv.1,hcv.2.1⟩ ⟨hdv.1,hdv.2.1⟩ hp
  rw [← capHalf_reflection_inverse view c hv hc,← capHalf_reflection_inverse view d hv hd,hh]


theorem dot_eq_slope (view h : Vec) (hz : h 2≠0) :
    dot view h=h 2*(view 2+view 0*(halfSlope h).1+view 1*(halfSlope h).2) := by
  unfold dot halfSlope
  field_simp
  ring

theorem visibleSlope_iff (view h : Vec) (hz : 0<h 2) :
    0<dot view h ↔ 0<view 2+view 0*(halfSlope h).1+view 1*(halfSlope h).2 := by
  rw [dot_eq_slope view h hz.ne']
  exact mul_pos_iff_of_pos_left hz

theorem slopeHalf_visible (view : Vec) (q : ℝ × ℝ)
    (hq : 0<view 2+view 0*q.1+view 1*q.2) : visibleHalfDomain view (slopeHalf q) := by
  have hz : 0<(slopeHalf q) 2 := normalizedReal_z_pos _ (by simp)
  refine ⟨normalizedReal_unit _ (dot_self_pos_of_z _ (by simp)),hz,?_⟩
  rw [visibleSlope_iff view _ hz,halfSlope_slopeHalf]
  exact hq

theorem capSlope_bijOn (view : Vec) (hv : dot view view=1) :
    Set.BijOn (fun c => halfSlope (capHalf view c)) {c | capDomain view c}
      {q | 0<view 2+view 0*q.1+view 1*q.2} := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    have hh := capHalf_mem_visible view c hv hc
    exact (visibleSlope_iff view _ hh.2.1).mp hh.2.2
  · intro c hc d hd he
    have hh := capHalf_mem_visible view c hv hc
    have hk := capHalf_mem_visible view d hv hd
    have heq := halfSlope_injOn ⟨hh.1,hh.2.1⟩ ⟨hk.1,hk.2.1⟩ he
    rw [← capHalf_reflection_inverse view c hv hc,← capHalf_reflection_inverse view d hv hd,heq]
  · intro q hq
    have hh := slopeHalf_visible view q hq
    refine ⟨reflected view (slopeHalf q),reflected_mem_cap view _ hv hh,?_⟩
    change halfSlope (capHalf view (reflected view (slopeHalf q)))=q
    rw [reflected_capHalf_inverse view _ hh,halfSlope_slopeHalf]


theorem stretchedCapSlope_bijOn (ax ay : ℝ) (view : Vec)
    (hax : ax≠0) (hay : ay≠0) (hv : dot view view=1) :
    Set.BijOn (stretchedCapSlope ax ay view) {c | capDomain view c}
      {q | 0<view 2+view 0*(q.1/ax)+view 1*(q.2/ay)} := by
  have hb := capSlope_bijOn view hv
  refine ⟨?_,stretchedCapSlope_injOn ax ay view hax hay hv,?_⟩
  · intro c hc
    have hp := hb.mapsTo hc
    simpa [stretchedCapSlope,hax,hay] using hp
  · intro q hq
    obtain ⟨c,hc,he⟩ := hb.surjOn (a := (q.1/ax,q.2/ay)) hq
    refine ⟨c,hc,?_⟩
    apply Prod.ext
    · have hx := congrArg Prod.fst he
      change ax*(halfSlope (capHalf view c)).1=q.1
      rw [hx];field_simp
    · have hy := congrArg Prod.snd he
      change ay*(halfSlope (capHalf view c)).2=q.2
      rw [hy];field_simp


theorem stretchedSlope_support (ax ay : ℝ) (view : Vec) (q : ℝ × ℝ)
    (hax : ax≠0) (hay : ay≠0) (hv : 0<view 2) :
    (0<normalizedReal (anisoAxes ax ay view) 2+
      normalizedReal (anisoAxes ax ay view) 0*(q.1/ax)+
      normalizedReal (anisoAxes ax ay view) 1*(q.2/ay)) ↔
    0<view 2+view 0*q.1+view 1*q.2 := by
  have hl := Real.sqrt_pos.mpr (dot_self_pos_of_z (anisoAxes ax ay view) (by simpa using hv))
  have he : normalizedReal (anisoAxes ax ay view) 2+
      normalizedReal (anisoAxes ax ay view) 0*(q.1/ax)+
      normalizedReal (anisoAxes ax ay view) 1*(q.2/ay)=
      (view 2+view 0*q.1+view 1*q.2)/sqrt (dot (anisoAxes ax ay view) (anisoAxes ax ay view)) := by
    simp [normalizedReal,anisoAxes]
    field_simp
  rw [he]
  exact div_pos_iff_of_pos_right hl

theorem anisotropicCapSlope_bijOn (ax ay : ℝ) (view : Vec)
    (hax : ax≠0) (hay : ay≠0) (hv : 0<view 2) :
    Set.BijOn (stretchedCapSlope ax ay (normalizedReal (anisoAxes ax ay view)))
      {c | capDomain (normalizedReal (anisoAxes ax ay view)) c}
      {q | 0<view 2+view 0*q.1+view 1*q.2} := by
  have hb := stretchedCapSlope_bijOn ax ay (normalizedReal (anisoAxes ax ay view)) hax hay
    (stretchedView_unit ax ay view hv)
  have he : {q : ℝ × ℝ | 0<normalizedReal (anisoAxes ax ay view) 2+
      normalizedReal (anisoAxes ax ay view) 0*(q.1/ax)+
      normalizedReal (anisoAxes ax ay view) 1*(q.2/ay)}=
      {q | 0<view 2+view 0*q.1+view 1*q.2} := by
    ext q
    exact stretchedSlope_support ax ay view q hax hay hv
  rwa [he] at hb


theorem anisotropicSampler_slope_coordinates (ax ay : ℝ) (view : Vec) (u v : ℝ)
    (hv : 0<view 2) (hv0 : 0≤v) (hv1 : v<1) :
    halfSlope (anisotropicCapHalf ax ay view u v)=
      stretchedCapSlope ax ay (normalizedReal (anisoAxes ax ay view))
        (capSample (normalizedReal (anisoAxes ax ay view)) u v) := by
  let s := normalizedReal (anisoAxes ax ay view)
  let c := capSample s u v
  have hc := capSample_mem s (stretchedView_unit ax ay view hv)
    (stretchedView_z_pos ax ay view hv) u v hv0 hv1
  have hz : 0<(capRaw s c) 2 := by dsimp [capRaw];linarith [hc.2]
  unfold anisotropicCapHalf
  rw [anisotropicCapRaw_clamp_inactive ax ay view hv u v hv0 hv1]
  change halfSlope (normalizedReal (anisoAxes ax ay (capRaw s c)))=stretchedCapSlope ax ay s c
  rw [halfSlope_anisoNormalized ax ay _ hz]
  unfold stretchedCapSlope
  change (ax*(halfSlope (capRaw s c)).1,ay*(halfSlope (capRaw s c)).2)=
    (ax*(halfSlope (normalizedReal (capRaw s c))).1,ay*(halfSlope (normalizedReal (capRaw s c))).2)
  rw [halfSlope_normalized _ hz]

end MtlxSpec.Transport
