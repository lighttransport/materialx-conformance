import Mathlib.MeasureTheory.Function.JacobianOneDim
import MtlxSpec.Extension.LightBsdfWalkStep
import MtlxSpec.Extension.LightBsdfWalkReverse

/-! EXT-SUPPORT: EXT-003 — the collision heights `lb_walk` samples have the density the path
integral uses.

`LightBsdfWalkStep` gives the law of a collision height as the push-forward of a uniform draw.
`LightBsdfWalkSumRefract` integrates `rate · attn / u`. This file shows they are the same measure
(`upCollision_eq`, `downCollision_eq`), and that the chance of escaping is the attenuation up to the
top (`upExit_eq`). -/

namespace MtlxSpec.LightBsdf.WalkHeightDensity
open MeasureTheory Set Real Walk WalkReverse
open scoped ENNReal

variable {lam k u : ℝ}

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height density of an upward ray at `u`. -/
theorem upCollision_eq (hlam : 0 < lam) (hu : 0 < u) (hu1 : u ≤ 1) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x, f x ∂upCollision lam u =
      ∫⁻ x in Ico u 1, ENNReal.ofReal (lam * (u / x) ^ lam / x) * f x := by
  have hc1 : u ^ lam ≤ 1 := rpow_le_one hu.le hu1 hlam.le
  have hc0 : 0 < u ^ lam := rpow_pos_of_pos hu _
  have mh : Measurable (upHeight lam u) := by
    unfold upHeight
    exact ((measurable_const.sub measurable_id).pow_const _).const_mul u
  set S : Set ℝ := Ico 0 (1 - u ^ lam) with hS
  set f' : ℝ → ℝ := fun r => u / lam * (1 - r) ^ (-1 / lam - 1) with hf'
  have hq : ∀ r ∈ S, 0 < 1 - r := fun r hr => by have := hr.2; linarith
  have hder : ∀ r ∈ S, HasDerivWithinAt (upHeight lam u) (f' r) S r := by
    intro r hr
    have h := (((hasDerivAt_id' r).const_sub 1).rpow_const (p := -1 / lam)
      (Or.inl (hq r hr).ne')).const_mul u
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']; ring
  have hmono : StrictMonoOn (upHeight lam u) S := by
    intro a ha b hb hab
    unfold upHeight
    refine mul_lt_mul_of_pos_left ?_ hu
    refine rpow_lt_rpow_of_neg (hq b hb) (by linarith) ?_
    rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos hlam)
  have himg : upHeight lam u '' S = Ico u 1 := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨upHeight_ge hlam hu hr.1 (by linarith [hq r hr]), ?_⟩
      have hlt : (1 - u ^ lam : ℝ) ∈ Icc 0 (1 - u ^ lam) := ⟨by linarith, le_rfl⟩
      refine lt_of_lt_of_le ?_ (upHeight_le_one (r := 1 - u ^ lam) hlam hu le_rfl)
      unfold upHeight
      refine mul_lt_mul_of_pos_left ?_ hu
      refine rpow_lt_rpow_of_neg (by linarith) (by linarith [hr.2]) ?_
      rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos hlam)
    · rintro ⟨hux, hx1⟩
      have hx : 0 < x := lt_of_lt_of_le hu hux
      have hux1 : u / x ≤ 1 := (div_le_one hx).2 hux
      have hp1 : (u / x) ^ lam ≤ 1 := rpow_le_one (div_pos hu hx).le hux1 hlam.le
      have hp0 : u ^ lam < (u / x) ^ lam := by
        refine rpow_lt_rpow hu.le ?_ hlam
        rw [lt_div_iff₀ hx]; nlinarith
      refine ⟨1 - (u / x) ^ lam, ⟨by linarith, by linarith⟩, ?_⟩
      unfold upHeight
      rw [sub_sub_cancel, ← rpow_mul (div_pos hu hx).le,
        show lam * (-1 / lam) = -1 by field_simp, rpow_neg_one, inv_div]
      field_simp
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ico) hder hmono.injOn
    (fun x => ENNReal.ofReal (lam * (u / x) ^ lam / x) * f x)
  rw [himg] at hcov
  rw [hcov]
  unfold upCollision
  rw [lintegral_map hf mh, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
  have hr0 := hq r hr
  have hpos : 0 < (1 - r) ^ (-1 / lam - 1) := rpow_pos_of_pos hr0 _
  have hd : 0 ≤ f' r := by simp only [hf']; exact (mul_pos (div_pos hu hlam) hpos).le
  have e : |f' r| * (lam * (u / upHeight lam u r) ^ lam / upHeight lam u r) = 1 := by
    rw [abs_of_nonneg hd]
    have hb : u / upHeight lam u r = (1 - r) ^ (1 / lam) := by
      unfold upHeight
      rw [show (-1 : ℝ) / lam = -(1 / lam) by ring, rpow_neg hr0.le]
      field_simp
    have hb2 : (u / upHeight lam u r) ^ lam = 1 - r := by
      rw [hb, ← rpow_mul hr0.le, one_div_mul_cancel hlam.ne', rpow_one]
    have hx : upHeight lam u r = u * (1 - r) ^ (-1 / lam) := rfl
    rw [hb2, hx]
    simp only [hf']
    have hs : (1 - r) ^ (-1 / lam - 1) * (1 - r) = (1 - r) ^ (-1 / lam) := by
      rw [rpow_sub_one hr0.ne', div_mul_cancel₀ _ hr0.ne']
    have h0 : (0:ℝ) < (1 - r) ^ (-1 / lam) := rpow_pos_of_pos hr0 _
    rw [← hs] at h0 ⊢
    have := hlam.ne'
    have := hu.ne'
    have := hr0.ne'
    have := hpos.ne'
    field_simp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), e, ENNReal.ofReal_one, one_mul]

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height density of a downward ray at `u`;
`k = 1 + Λ`. -/
theorem downCollision_eq (hk : 0 < k) (hu : 0 < u) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂downCollision k u =
      ∫⁻ x in Ioc 0 u, ENNReal.ofReal (k * (x / u) ^ k / x) * f x := by
  have mh : Measurable (downHeight k u) := by
    unfold downHeight
    exact ((measurable_const.sub measurable_id).pow_const _).const_mul u
  set S : Set ℝ := Ico (0 : ℝ) 1 with hS
  set f' : ℝ → ℝ := fun r => -(u / k * (1 - r) ^ (1 / k - 1)) with hf'
  have hq : ∀ r ∈ S, 0 < 1 - r := fun r hr => by have := hr.2; linarith
  have hk' : 0 < 1 / k := div_pos one_pos hk
  have hder : ∀ r ∈ S, HasDerivWithinAt (downHeight k u) (f' r) S r := by
    intro r hr
    have h := (((hasDerivAt_id' r).const_sub 1).rpow_const (p := 1 / k)
      (Or.inl (hq r hr).ne')).const_mul u
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']; ring
  have hanti : StrictAntiOn (downHeight k u) S := by
    intro a ha b hb hab
    unfold downHeight
    refine mul_lt_mul_of_pos_left ?_ hu
    exact rpow_lt_rpow (hq b hb).le (by linarith) hk'
  have himg : downHeight k u '' S = Ioc 0 u := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨mul_pos hu (rpow_pos_of_pos (hq r hr) _), ?_⟩
      exact (downHeight_mem hk hu.le hr.1 (by linarith [hq r hr])).2
    · rintro ⟨hx, hxu⟩
      have hb0 : 0 < x / u := div_pos hx hu
      have hb1 : x / u ≤ 1 := (div_le_one hu).2 hxu
      have hp0 : 0 < (x / u) ^ k := rpow_pos_of_pos hb0 _
      have hp1 : (x / u) ^ k ≤ 1 := rpow_le_one hb0.le hb1 hk.le
      refine ⟨1 - (x / u) ^ k, ⟨by linarith, by linarith⟩, ?_⟩
      unfold downHeight
      rw [sub_sub_cancel, ← rpow_mul hb0.le, mul_one_div_cancel hk.ne', rpow_one]
      field_simp
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ico) hder hanti.injOn
    (fun x => ENNReal.ofReal (k * (x / u) ^ k / x) * f x)
  rw [himg] at hcov
  rw [hcov]
  unfold downCollision
  rw [lintegral_map hf mh, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
  have hr0 := hq r hr
  have hpos : 0 < (1 - r) ^ (1 / k - 1) := rpow_pos_of_pos hr0 _
  have e : |f' r| * (k * (downHeight k u r / u) ^ k / downHeight k u r) = 1 := by
    have ha : |f' r| = u / k * (1 - r) ^ (1 / k - 1) := by
      simp only [hf', abs_neg]; exact abs_of_nonneg (mul_pos (div_pos hu hk) hpos).le
    have hb : downHeight k u r / u = (1 - r) ^ (1 / k) := by
      unfold downHeight; field_simp
    have hb2 : (downHeight k u r / u) ^ k = 1 - r := by
      rw [hb, ← rpow_mul hr0.le, one_div_mul_cancel hk.ne', rpow_one]
    have hx : downHeight k u r = u * (1 - r) ^ (1 / k) := rfl
    rw [ha, hb2, hx]
    have hs : (1 - r) ^ (1 / k - 1) * (1 - r) = (1 - r) ^ (1 / k) := by
      rw [rpow_sub_one hr0.ne', div_mul_cancel₀ _ hr0.ne']
    rw [← hs]
    have := hk.ne'
    have := hu.ne'
    have := hr0.ne'
    have := hpos.ne'
    field_simp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), e, ENNReal.ofReal_one, one_mul]

/-- SPEC: MaterialX.PBRSpec.md L375-389. The densities are `rate · attn / x`, and the chance of
escaping is the attenuation up to the top. -/
theorem upExit_eq {x : ℝ} (hlam : 0 < lam) (hu : 0 < u) (hu1 : u ≤ 1) :
    upExit lam u = ENNReal.ofReal (attn ⟨lam, true⟩ (log u) 0) ∧
      (0 < x → u ≤ x →
        lam * (u / x) ^ lam / x = rate ⟨lam, true⟩ * attn ⟨lam, true⟩ (log u) (log x) / x) := by
  have hr : rate ⟨lam, true⟩ = lam := by simp [rate]
  have ha : ∀ y, 0 < y → u ≤ y → attn ⟨lam, true⟩ (log u) (log y) = (u / y) ^ lam := by
    intro y hy huy
    have hl : log u ≤ log y := log_le_log hu huy
    unfold attn
    rw [if_pos (by simpa using hl), hr, abs_of_nonneg (by linarith),
      rpow_def_of_pos (div_pos hu hy), log_div hu.ne' hy.ne']
    congr 1; ring
  constructor
  · have h1 := ha 1 one_pos hu1
    rw [log_one, div_one] at h1
    rw [h1]; rfl
  · intro hx hux
    rw [ha x hx hux, hr]

/-- SPEC: MaterialX.PBRSpec.md L375-389. The downward density is `rate · attn / x`. -/
theorem down_density_eq {x : ℝ} (hx : 0 < x) (hxu : x ≤ u) :
    (lam + 1) * (x / u) ^ (lam + 1) / x =
      rate ⟨lam, false⟩ * attn ⟨lam, false⟩ (log u) (log x) / x := by
  have hu : 0 < u := lt_of_lt_of_le hx hxu
  have hl : log x ≤ log u := log_le_log hx hxu
  have hr : rate ⟨lam, false⟩ = lam + 1 := by simp [rate]
  have ha : attn ⟨lam, false⟩ (log u) (log x) = (x / u) ^ (lam + 1) := by
    unfold attn
    rw [if_pos (by simpa using hl), hr, abs_of_nonpos (by linarith),
      rpow_def_of_pos (div_pos hx hu), log_div hx.ne' hu.ne']
    congr 1; ring
  rw [ha, hr]

end MtlxSpec.LightBsdf.WalkHeightDensity
