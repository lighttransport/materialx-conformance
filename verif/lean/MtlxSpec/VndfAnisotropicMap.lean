import MtlxSpec.VndfSphericalCap

/-!
# Real anisotropic spherical-cap sampler
SPEC: MaterialX.PBRSpec.md L319-350
Models stretch-view, cap sampling, raw-normal addition, Z clamp and normalized
stretch-back from sample_conductor_vndf. Density transport and finite binary32
error bounds remain separate from these real map and probability theorems.
-/
namespace MtlxSpec.Transport
open Real MeasureTheory
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def normalizedReal (v : Vec) : Vec := fun i => v i/sqrt (dot v v)
noncomputable def anisoAxes (ax ay : ℝ) (v : Vec) : Vec := ![ax*v 0,ay*v 1,v 2]

theorem dot_self_pos_of_z (v : Vec) (hz : 0<v 2) : 0<dot v v := by
  unfold dot
  nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_pos_of_pos hz]

theorem normalizedReal_unit (v : Vec) (hq : 0<dot v v) : dot (normalizedReal v) (normalizedReal v)=1 := by
  calc
    _ = dot v v/(sqrt (dot v v))^2 := by unfold normalizedReal dot;ring
    _ = 1 := by rw [Real.sq_sqrt hq.le];exact div_self hq.ne'

theorem normalizedReal_z_pos (v : Vec) (hz : 0<v 2) : 0<normalizedReal v 2 :=
  div_pos hz (Real.sqrt_pos.mpr (dot_self_pos_of_z v hz))

theorem dot_normalizedReal_left (v w : Vec) : dot (normalizedReal v) w=dot v w/sqrt (dot v v) := by
  let l := sqrt (dot v v)
  change (v 0/l)*w 0+(v 1/l)*w 1+(v 2/l)*w 2=(v 0*w 0+v 1*w 1+v 2*w 2)/l
  ring

theorem dot_normalizedReal_right (v w : Vec) : dot v (normalizedReal w)=dot v w/sqrt (dot w w) := by
  rw [dot_comm v (normalizedReal w),dot_normalizedReal_left,dot_comm w v]

@[simp] theorem anisoAxes_z (ax ay : ℝ) (v : Vec) : anisoAxes ax ay v 2=v 2 := rfl

theorem anisoAxes_adjoint (ax ay : ℝ) (v w : Vec) : dot v (anisoAxes ax ay w)=dot (anisoAxes ax ay v) w := by
  simp [dot,anisoAxes];ring

noncomputable def anisotropicCapRaw (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  let stretched := normalizedReal (anisoAxes ax ay view)
  let cap := capSample stretched u v
  let h := capRaw stretched cap
  ![ax*h 0,ay*h 1,max (h 2) 0]
noncomputable def anisotropicCapHalf (ax ay : ℝ) (view : Vec) (u v : ℝ) : Vec :=
  normalizedReal (anisotropicCapRaw ax ay view u v)

theorem stretchedView_unit (ax ay : ℝ) (view : Vec) (hv : 0<view 2) :
    dot (normalizedReal (anisoAxes ax ay view)) (normalizedReal (anisoAxes ax ay view))=1 :=
  normalizedReal_unit _ (dot_self_pos_of_z _ (by simpa using hv))

theorem stretchedView_z_pos (ax ay : ℝ) (view : Vec) (hv : 0<view 2) :
    0<normalizedReal (anisoAxes ax ay view) 2 := normalizedReal_z_pos _ (by simpa using hv)

theorem anisotropicCapRaw_clamp_inactive (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    anisotropicCapRaw ax ay view u v=
      anisoAxes ax ay (capRaw (normalizedReal (anisoAxes ax ay view))
        (capSample (normalizedReal (anisoAxes ax ay view)) u v)) := by
  have hcl := capSample_raw_clamp_inactive _ (stretchedView_unit ax ay view hv) (stretchedView_z_pos ax ay view hv) u v hv0 hv1
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hcl

theorem anisotropicCapHalf_visible (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) : visibleHalfDomain view (anisotropicCapHalf ax ay view u v) := by
  let sv := anisoAxes ax ay view
  let l := sqrt (dot sv sv)
  let s := normalizedReal sv
  let cap := capSample s u v
  let r := capRaw s cap
  let a := anisoAxes ax ay r
  have hl : 0<l := Real.sqrt_pos.mpr (dot_self_pos_of_z sv (by simpa [sv] using hv))
  have hs : dot s s=1 := stretchedView_unit ax ay view hv
  have hsz : 0<s 2 := stretchedView_z_pos ax ay view hv
  have hc : capDomain s cap := capSample_mem s hs hsz u v hv0 hv1
  have hrz : 0<r 2 := by dsimp [r,capRaw];linarith [hc.2]
  have haz : 0<a 2 := by simpa [a] using hrz
  have hi : dot s r=dot s cap+dot s s := by
    change s 0*(cap 0+s 0)+s 1*(cap 1+s 1)+s 2*(cap 2+s 2)=
      (s 0*cap 0+s 1*cap 1+s 2*cap 2)+(s 0*s 0+s 1*s 1+s 2*s 2)
    ring
  have hip : 0<dot s r := by
    have hq := capRaw_norm s cap hs hc.1
    have hqp := capRaw_norm_pos s cap hc.2
    rw [hi,hs]
    linarith
  have hscale : l*dot s r=dot sv r := by
    change l*dot (normalizedReal sv) r=dot sv r
    rw [dot_normalizedReal_left]
    change l*(dot sv r/l)=dot sv r
    field_simp
  have hadj : dot view a=l*dot s r := by
    dsimp [a]
    rw [anisoAxes_adjoint]
    exact hscale.symm
  unfold anisotropicCapHalf
  rw [anisotropicCapRaw_clamp_inactive ax ay view hv u v hv0 hv1]
  change visibleHalfDomain view (normalizedReal a)
  refine ⟨normalizedReal_unit _ (dot_self_pos_of_z a haz),normalizedReal_z_pos a haz,?_⟩
  rw [dot_normalizedReal_right,hadj]
  exact div_pos (mul_pos hl hip) (Real.sqrt_pos.mpr (dot_self_pos_of_z a haz))

theorem normalizedReal_measurable : Measurable normalizedReal := by
  apply Measurable.of_eval
  intro i
  unfold normalizedReal dot
  fun_prop

theorem anisotropicCapRaw_continuous (ax ay : ℝ) (view : Vec) :
    Continuous (fun p : ℝ×ℝ => anisotropicCapRaw ax ay view p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [anisotropicCapRaw,capRaw,capSample,capPoint,capZ,anisoAxes] <;> fun_prop

theorem anisotropicCapHalf_measurable (ax ay : ℝ) (view : Vec) :
    Measurable (fun p : ℝ×ℝ => anisotropicCapHalf ax ay view p.1 p.2) :=
  normalizedReal_measurable.comp (anisotropicCapRaw_continuous ax ay view).measurable

noncomputable def anisotropicCapSampleMeasure (ax ay : ℝ) (view : Vec) : Measure Vec :=
  capInputMeasure.map (fun p => anisotropicCapHalf ax ay view p.1 p.2)

theorem anisotropicCapSampleMeasure_probability (ax ay : ℝ) (view : Vec) :
    IsProbabilityMeasure (anisotropicCapSampleMeasure ax ay view) :=
  (Measure.isProbabilityMeasure_map_iff (anisotropicCapHalf_measurable ax ay view).aemeasurable).2 capInputMeasure_probability

theorem anisotropicCapSampleMeasure_visible (ax ay : ℝ) (view : Vec) (hv : 0<view 2) :
    ∀ᵐ half ∂anisotropicCapSampleMeasure ax ay view, visibleHalfDomain view half := by
  have hn : Measurable (fun h : Vec => dot h h) := by unfold dot;fun_prop
  have hd : Measurable (fun h : Vec => dot view h) := by unfold dot;fun_prop
  have hp : MeasurableSet {h : Vec | visibleHalfDomain view h} := by
    exact (measurableSet_eq_fun hn measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply (2:Fin 3))).inter (measurableSet_lt measurable_const hd))
  apply (ae_map_iff (anisotropicCapHalf_measurable ax ay view).aemeasurable hp).2
  unfold capInputMeasure
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ).prod (volume:Measure ℝ)) (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  exact anisotropicCapHalf_visible ax ay view hv p.1 p.2 hp.2.1 hp.2.2

end MtlxSpec.Transport
