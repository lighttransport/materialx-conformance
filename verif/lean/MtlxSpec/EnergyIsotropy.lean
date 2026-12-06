import MtlxSpec.EnergyDisc

/-!
# Azimuth of the outgoing direction is immaterial

SPEC: MaterialX.PBRSpec.md L319-330
`EnergyDisc.ggxAlbedoDisc_le_one` fixes `wo = (s, 0, c)`. For an arbitrary azimuth,
`wo = (a, b, c)` with `a² + b² = s²`, the disc is rotated by the matrix taking `(a, b)` to `(s, 0)`;
this map preserves the unit disc, the height `w`, and Lebesgue measure, and turns
`T = 1 + a x + b y + c w` into `1 + s x' + c w`. Hence the albedo does not depend on the azimuth
and the bound holds for every `wo` above the surface.
-/
namespace MtlxSpec
open MeasureTheory Real Set
open scoped ENNReal

/-- `T = |wi + wo|² / 2` for a general outgoing direction `wo = (a, b, c)`. -/
noncomputable def TfunG (a b c : ℝ) (p : ℝ × ℝ) : ℝ := 1 + a * p.1 + b * p.2 + c * hgt p

/-- Lobe response at the disc point `p` for a general outgoing direction. -/
noncomputable def lobeDiscG (α f0 f90 a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  lightRtGgxSpecular α ((hgt p + c) / Real.sqrt (2 * TfunG a b c p)) c (hgt p)
    (Real.sqrt (2 * TfunG a b c p) / 2) f0 f90

/-- Rotation of the plane taking `(a, b)/s` to `(1, 0)`. -/
noncomputable def rotMat (a b s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a / s, b / s; -b / s, a / s]).toContinuousLinearMap

theorem rotMat_apply (a b s : ℝ) (p : ℝ × ℝ) :
    rotMat a b s p = ((a * p.1 + b * p.2) / s, (-b * p.1 + a * p.2) / s) := by
  unfold rotMat
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simp [div_mul_eq_mul_div, add_div]

theorem det_rotMat (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) :
    (rotMat a b s).det = 1 := by
  unfold rotMat
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  field_simp
  nlinarith [hab]

theorem rot_norm (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) (p : ℝ × ℝ) :
    (rotMat a b s p).1 ^ 2 + (rotMat a b s p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [rotMat_apply]
  simp only
  field_simp
  nlinarith [hab]

theorem rot_mem (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) (p : ℝ × ℝ) :
    rotMat a b s p ∈ discU ↔ p ∈ discU := by
  simp only [discU, mem_setOf_eq, rot_norm a b s hs hab]

theorem rot_hgt (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) (p : ℝ × ℝ) :
    hgt (rotMat a b s p) = hgt p := by
  unfold hgt
  have := rot_norm a b s hs hab p
  congr 1
  linarith

theorem rot_T (a b s c : ℝ) (hs : 0 < s) (p : ℝ × ℝ) (hab : a ^ 2 + b ^ 2 = s ^ 2) :
    Tfun s c (rotMat a b s p) = TfunG a b c p := by
  unfold Tfun TfunG
  rw [rot_hgt a b s hs hab, rotMat_apply]
  simp only
  field_simp
  ring

theorem lobeDiscG_eq (α f0 f90 a b s c : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2)
    (p : ℝ × ℝ) :
    lobeDiscG α f0 f90 a b c p = lobeDisc α f0 f90 s c (rotMat a b s p) := by
  unfold lobeDiscG lobeDisc nhfun
  rw [rot_hgt a b s hs hab, rot_T a b s c hs p hab]

theorem rot_image (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) :
    (rotMat a b s) '' discU = discU := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (rot_mem a b s hs hab p).2 hp
  · intro hq
    refine ⟨((a * q.1 - b * q.2) / s, (b * q.1 + a * q.2) / s), ?_, ?_⟩
    · have : rotMat a b s ((a * q.1 - b * q.2) / s, (b * q.1 + a * q.2) / s) = q := by
        rw [rotMat_apply]
        ext
        · simp only; field_simp; linear_combination q.1 * hab
        · simp only; field_simp; linear_combination q.2 * hab
      rw [← rot_mem a b s hs hab, this]; exact hq
    · rw [rotMat_apply]
      ext
      · simp only; field_simp; linear_combination q.1 * hab
      · simp only; field_simp; linear_combination q.2 * hab

theorem rot_injective (a b s : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) :
    Function.Injective (rotMat a b s) := by
  intro p p' h
  rw [rotMat_apply, rotMat_apply] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : a * p.1 + b * p.2 = a * p'.1 + b * p'.2 := by
    field_simp at h1; linarith
  have e2 : -b * p.1 + a * p.2 = -b * p'.1 + a * p'.2 := by
    field_simp at h2; linarith
  have hs2 : 0 < a ^ 2 + b ^ 2 := by rw [hab]; positivity
  have k1 : (a ^ 2 + b ^ 2) * (p.1 - p'.1) = 0 := by linear_combination a * e1 - b * e2
  have k2 : (a ^ 2 + b ^ 2) * (p.2 - p'.2) = 0 := by linear_combination b * e1 + a * e2
  ext
  · have := (mul_eq_zero.1 k1).resolve_left hs2.ne'; linarith
  · have := (mul_eq_zero.1 k2).resolve_left hs2.ne'; linarith

/-- The albedo integral is invariant under the azimuth of `wo`. -/
theorem lintegral_lobeDiscG (α f0 f90 a b s c : ℝ) (hs : 0 < s) (hab : a ^ 2 + b ^ 2 = s ^ 2) :
    ∫⁻ p in discU, ENNReal.ofReal (lobeDiscG α f0 f90 a b c p) =
      ∫⁻ p in discU, ENNReal.ofReal (lobeDisc α f0 f90 s c p) := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ)))
    (f := rotMat a b s) (f' := fun _ => rotMat a b s) measurableSet_discU
    (fun p _ => (rotMat a b s).hasFDerivAt.hasFDerivWithinAt)
    (rot_injective a b s hs hab).injOn (fun q => ENNReal.ofReal (lobeDisc α f0 f90 s c q))
  rw [rot_image a b s hs hab, det_rotMat a b s hs hab] at hcov
  rw [hcov]
  apply setLIntegral_congr_fun measurableSet_discU
  intro p _
  simp [lobeDiscG_eq α f0 f90 a b s c hs hab p]

/-- **GGX specular albedo ≤ 1 for any outgoing direction `wo = (a, b, c)`** above the surface
(unit length, `c > 0`), roughness `α > 0`, Fresnel endpoints in `[0, 1]`. -/
theorem ggxAlbedoDiscG_le_one (α f0 f90 a b c : ℝ) (hα : 0 < α) (hc : 0 < c)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90)
    (h90' : f90 ≤ 1) :
    ∫⁻ p in discU, ENNReal.ofReal (lobeDiscG α f0 f90 a b c p) ≤ 1 := by
  by_cases hz : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha; subst hb
    have hc2 : (0:ℝ) ^ 2 + c ^ 2 = 1 := by nlinarith [hu]
    have := ggxAlbedoDisc_le_one α f0 f90 0 c hα le_rfl hc hc2 h0 h0' h90 h90'
    refine le_of_eq_of_le ?_ this
    apply setLIntegral_congr_fun measurableSet_discU
    intro p _
    simp [lobeDiscG, lobeDisc, nhfun, TfunG, Tfun]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    set s := Real.sqrt (a ^ 2 + b ^ 2) with hsdef
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hab : a ^ 2 + b ^ 2 = s ^ 2 := (Real.sq_sqrt hpos.le).symm
    have hsc : s ^ 2 + c ^ 2 = 1 := by rw [← hab]; exact hu
    rw [lintegral_lobeDiscG α f0 f90 a b s c hs hab]
    exact ggxAlbedoDisc_le_one α f0 f90 s c hα hs.le hc hsc h0 h0' h90 h90'

end MtlxSpec
