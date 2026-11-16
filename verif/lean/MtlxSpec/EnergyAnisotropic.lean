import MtlxSpec.EnergyIsotropy
import MtlxSpec.DielectricEnergy

/-!
# Anisotropic visible-normal normalization
SPEC: MaterialX.PBRSpec.md L319-330, L1111-1165
The slope-plane density is stretched independently in the two tangent axes.
These identities are intended to connect the actual anisotropic GGX proposal
to joint reflection/transmission power integration, rather than assuming that
an arbitrary proposal is normalized.
-/
namespace MtlxSpec
open MeasureTheory Real Set
open scoped ENNReal
set_option maxHeartbeats 1000000

/-- The isotropic unit-roughness slope identity is homogeneous in the view
vector. No unit-length premise is needed in these stretched coordinates. -/
theorem lintegral_slope_plane_homogeneous (s c : ℝ) (hs : 0 ≤ s) (hc : 0 < c) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c+s*q.1)) =
      ENNReal.ofReal ((c+Real.sqrt (s^2+c^2))/2) := by
  let l := Real.sqrt (s^2+c^2)
  have hl : 0 < l := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg s])
  have hl2 : l^2=s^2+c^2 := Real.sq_sqrt (by positivity)
  have hunit : (s/l)^2+(c/l)^2=1 := by
    field_simp
    nlinarith [hl2]
  have h := lintegral_slope_plane 1 (s/l) (c/l) (by norm_num)
    (div_nonneg hs hl.le) (div_pos hc hl) hunit
  simp only [one_pow,sub_self,zero_mul,add_zero,Real.sqrt_one] at h
  have hp : ∀ q : ℝ × ℝ,
      ENNReal.ofReal (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c+s*q.1)) =
      ENNReal.ofReal l * ENNReal.ofReal
        (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c/l+(s/l)*q.1)) := by
    intro q
    rw [← ENNReal.ofReal_mul hl.le]
    congr 1
    have hm : l*max 0 (c/l+(s/l)*q.1)=max 0 (c+s*q.1) := by
      rw [mul_max_of_nonneg _ _ hl.le,mul_zero]
      congr 1
      field_simp
    calc _ = (1/(π*(1+q.1^2+q.2^2)^2))*(l*max 0 (c/l+(s/l)*q.1)) := by rw [hm]
         _ = _ := by ring
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h,← ENNReal.ofReal_mul hl.le]
  congr 1
  dsimp [l]
  field_simp

/-- Arbitrary tangent view components are reduced by a measure-preserving plane
rotation, before applying the homogeneous scalar slope identity. -/
theorem lintegral_slope_plane_vector (a b c : ℝ) (hc : 0 < c) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c+a*q.1+b*q.2)) =
      ENNReal.ofReal ((c+Real.sqrt (a^2+b^2+c^2))/2) := by
  let s := Real.sqrt (a^2+b^2)
  have hs2 : s^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hz : s=0
  · have ha : a=0 := by rw [hz] at hs2; nlinarith [sq_nonneg b]
    have hb : b=0 := by rw [hz] at hs2; nlinarith [sq_nonneg a]
    simpa [ha,hb] using lintegral_slope_plane_homogeneous 0 c (by norm_num) hc
  · have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    have hab : a^2+b^2=s^2 := hs2.symm
    have hsurj : Function.Surjective (rotMat a b s) := by
      intro q
      refine ⟨((a*q.1-b*q.2)/s,(b*q.1+a*q.2)/s),?_⟩
      rw [rotMat_apply]
      ext
      · simp only; field_simp; linear_combination q.1*hab
      · simp only; field_simp; linear_combination q.2*hab
    haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure (ℝ × ℝ))) (f := rotMat a b s) (f' := fun _ => rotMat a b s)
      MeasurableSet.univ (fun p _ => (rotMat a b s).hasFDerivAt.hasFDerivWithinAt)
      (rot_injective a b s hs hab).injOn
      (fun q => ENNReal.ofReal (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c+s*q.1)))
    rw [Set.image_univ,Set.range_eq_univ.mpr hsurj,det_rotMat a b s hs hab] at hcov
    simp only [abs_one,ENNReal.ofReal_one,one_mul,Measure.restrict_univ] at hcov
    have heq : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal
        (1/(π*(1+q.1^2+q.2^2)^2)*max 0 (c+a*q.1+b*q.2))) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        (1/(π*(1+(rotMat a b s p).1^2+(rotMat a b s p).2^2)^2)*max 0 (c+s*(rotMat a b s p).1)) := by
      apply lintegral_congr
      intro p
      have hd : 1+(rotMat a b s p).1^2+(rotMat a b s p).2^2=1+p.1^2+p.2^2 := by
        linarith [rot_norm a b s hs hab p]
      have hv : s*(rotMat a b s p).1=a*p.1+b*p.2 := by
        rw [rotMat_apply]; simp only; field_simp
      rw [hd,hv]
      congr 3 <;> ring
    rw [heq,← hcov,lintegral_slope_plane_homogeneous s c hs.le hc,hs2]

/-- SPEC: MaterialX.PBRSpec.md L319-330. Anisotropic GGX slope density. -/
noncomputable def ggxSlopeAnisotropic (ax ay : ℝ) (q : ℝ × ℝ) : ℝ :=
  1/(π*ax*ay*(1+(q.1/ax)^2+(q.2/ay)^2)^2)

noncomputable def anisoStretch (ax ay : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![ax,0;0,ay]).toContinuousLinearMap

theorem anisoStretch_apply (ax ay : ℝ) (p : ℝ × ℝ) : anisoStretch ax ay p=(ax*p.1,ay*p.2) := by
  unfold anisoStretch
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simp

theorem anisoStretch_det (ax ay : ℝ) : (anisoStretch ax ay).det=ax*ay := by
  simp [anisoStretch,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]

/-- The actual anisotropic density's visible projected area is the Smith
normalizer. The independent tangent-axis stretches contribute their Jacobian. -/
theorem lintegral_slope_anisotropic (ax ay vx vy c : ℝ)
    (hx : 0 < ax) (hy : 0 < ay) (hc : 0 < c) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (ggxSlopeAnisotropic ax ay q*max 0 (c+vx*q.1+vy*q.2)) =
      ENNReal.ofReal ((c+Real.sqrt ((ax*vx)^2+(ay*vy)^2+c^2))/2) := by
  have hinj : Function.Injective (anisoStretch ax ay) := by
    intro p q h
    simp only [anisoStretch_apply,Prod.mk.injEq] at h
    ext
    · exact mul_left_cancel₀ hx.ne' h.1
    · exact mul_left_cancel₀ hy.ne' h.2
  have hsurj : Function.Surjective (anisoStretch ax ay) := by
    intro q
    refine ⟨(q.1/ax,q.2/ay),?_⟩
    rw [anisoStretch_apply]
    ext <;> field_simp
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (ℝ × ℝ))) (f := anisoStretch ax ay) (f' := fun _ => anisoStretch ax ay)
    MeasurableSet.univ (fun p _ => (anisoStretch ax ay).hasFDerivAt.hasFDerivWithinAt)
    hinj.injOn
    (fun q => ENNReal.ofReal (ggxSlopeAnisotropic ax ay q*max 0 (c+vx*q.1+vy*q.2)))
  rw [Set.image_univ,Set.range_eq_univ.mpr hsurj,anisoStretch_det] at hcov
  simp only [Measure.restrict_univ,abs_of_pos (mul_pos hx hy)] at hcov
  rw [hcov]
  calc _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        (1/(π*(1+p.1^2+p.2^2)^2)*max 0 (c+(ax*vx)*p.1+(ay*vy)*p.2)) := by
         apply lintegral_congr
         intro p
         rw [← ENNReal.ofReal_mul (mul_nonneg hx.le hy.le)]
         congr 1
         rw [anisoStretch_apply]
         dsimp [ggxSlopeAnisotropic]
         have hw : c+vx*(ax*p.1)+vy*(ay*p.2)=c+(ax*vx)*p.1+(ay*vy)*p.2 := by ring
         rw [hw]
         field_simp [hx.ne',hy.ne']
       _ = _ := lintegral_slope_plane_vector (ax*vx) (ay*vy) c hc

/-- SPEC: MaterialX.PBRSpec.md L319-330, L1111-1165. Smith projected area. -/
noncomputable def anisotropicVisibleArea (ax ay vx vy c : ℝ) : ℝ :=
  (c+Real.sqrt ((ax*vx)^2+(ay*vy)^2+c^2))/2

theorem anisotropicVisibleArea_pos (ax ay vx vy c : ℝ) (hc : 0 < c) :
    0 < anisotropicVisibleArea ax ay vx vy c := by
  unfold anisotropicVisibleArea
  positivity

/-- SPEC: MaterialX.PBRSpec.md L319-330, L1111-1165. Visible-normal slope density. -/
noncomputable def anisotropicVisibleDensity (ax ay vx vy c : ℝ) (q : ℝ × ℝ) : ℝ :=
  (anisotropicVisibleArea ax ay vx vy c)⁻¹ *
    (ggxSlopeAnisotropic ax ay q*max 0 (c+vx*q.1+vy*q.2))

theorem anisotropicVisibleDensity_nonneg (ax ay vx vy c : ℝ) (hx : 0 < ax) (hy : 0 < ay)
    (hc : 0 < c) (q : ℝ × ℝ) : 0 ≤ anisotropicVisibleDensity ax ay vx vy c q := by
  unfold anisotropicVisibleDensity ggxSlopeAnisotropic
  have ha := anisotropicVisibleArea_pos ax ay vx vy c hc
  positivity

theorem lintegral_anisotropicVisibleDensity (ax ay vx vy c : ℝ)
    (hx : 0 < ax) (hy : 0 < ay) (hc : 0 < c) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (anisotropicVisibleDensity ax ay vx vy c q)=1 := by
  have ha := anisotropicVisibleArea_pos ax ay vx vy c hc
  unfold anisotropicVisibleDensity
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_slope_anisotropic ax ay vx vy c hx hy hc]
  change ENNReal.ofReal (anisotropicVisibleArea ax ay vx vy c)⁻¹ *
    ENNReal.ofReal (anisotropicVisibleArea ax ay vx vy c)=1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]

/-- The concrete visible-normal slope measure, not an assumed normalized proposal. -/
noncomputable def anisotropicVisibleMeasure (ax ay vx vy c : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun q => ENNReal.ofReal (anisotropicVisibleDensity ax ay vx vy c q))

theorem anisotropicVisibleMeasure_probability (ax ay vx vy c : ℝ)
    (hx : 0 < ax) (hy : 0 < ay) (hc : 0 < c) :
    IsProbabilityMeasure (anisotropicVisibleMeasure ax ay vx vy c) := by
  constructor
  rw [anisotropicVisibleMeasure,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  exact lintegral_anisotropicVisibleDensity ax ay vx vy c hx hy hc

/-- SPEC: MaterialX.PBRSpec.md L1111-1165. Anisotropic Smith Lambda for a
positive normal component; lower-hemisphere directions use its absolute value. -/
noncomputable def anisotropicSmithLambda (ax ay vx vy c : ℝ) : ℝ :=
  (Real.sqrt ((ax*vx)^2+(ay*vy)^2+c^2)/c-1)/2

theorem anisotropicSmithLambda_nonneg (ax ay vx vy c : ℝ) (hc : 0 < c) :
    0 ≤ anisotropicSmithLambda ax ay vx vy c := by
  have hs : c ≤ Real.sqrt ((ax*vx)^2+(ay*vy)^2+c^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (ax*vx),sq_nonneg (ay*vy)]
  have hd : 1 ≤ Real.sqrt ((ax*vx)^2+(ay*vy)^2+c^2)/c := (le_div_iff₀ hc).2 (by simpa using hs)
  unfold anisotropicSmithLambda
  linarith

/-- SPEC: MaterialX.PBRSpec.md L1111-1165. G2/G1 is the accepted branch's
masking fraction under the visible-normal proposal. -/
noncomputable def smithVisibleFraction (lambdaView lambdaLight : ℝ) : ℝ :=
  (1+lambdaView)/(1+lambdaView+lambdaLight)

theorem smithVisibleFraction_range (lv ll : ℝ) (hv : 0 ≤ lv) (hl : 0 ≤ ll) :
    0 ≤ smithVisibleFraction lv ll ∧ smithVisibleFraction lv ll ≤ 1 := by
  have hd : 0 < 1+lv+ll := by linarith
  unfold smithVisibleFraction
  exact ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).2 (by linarith)⟩

theorem anisotropicSmithG1_normalizer (ax ay vx vy c : ℝ) (hc : 0 < c) :
    (1/(1+anisotropicSmithLambda ax ay vx vy c))/c=
      (anisotropicVisibleArea ax ay vx vy c)⁻¹ := by
  rw [div_div,one_div]
  congr 1
  unfold anisotropicSmithLambda anisotropicVisibleArea
  field_simp
  ring

/-- The joint power theorem now uses the normalized actual anisotropic proposal;
Fresnel bounds and branch-visibility bounds remain explicit transport premises. -/
theorem anisotropic_dielectric_integrated_budget (ax ay vx vy c : ℝ)
    (hx : 0 < ax) (hy : 0 < ay) (hc : 0 < c)
    (f mr mt : ℝ × ℝ → ℝ) (hf : Measurable f) (hr : Measurable mr) (ht : Measurable mt)
    (hfb : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
    (hrb : ∀ q, 0 ≤ mr q ∧ mr q ≤ 1) (htb : ∀ q, 0 ≤ mt q ∧ mt q ≤ 1) :
    let μ := anisotropicVisibleMeasure ax ay vx vy c
    0 ≤ (∫ q, f q*mr q ∂μ) ∧ 0 ≤ (∫ q, (1-f q)*mt q ∂μ) ∧
      (∫ q, f q*mr q ∂μ)+(∫ q, (1-f q)*mt q ∂μ) ≤ 1 := by
  letI := anisotropicVisibleMeasure_probability ax ay vx vy c hx hy hc
  exact dielectric_integrated_budget _ _ _ _ hf hr ht hfb hrb htb

end MtlxSpec
