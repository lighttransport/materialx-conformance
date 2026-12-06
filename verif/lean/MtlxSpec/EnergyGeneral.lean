import MtlxSpec.Energy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# GGX specular albedo for general view directions (conditional on two sphere facts)

SPEC: MaterialX.PBRSpec.md L319-330 (GGX), L1111-1165
For an abstract measure `σ` standing for the area measure of the unit sphere, the directional albedo
`∫ f(wi, wo) (n·wi) dσ(wi)` of LightRT's isotropic GGX specular lobe is at most 1, for every
outgoing direction `wo` above the surface, **assuming two classical facts about `σ`**:

* `ReflectionPushforward σ wo`: the reflection `h ↦ 2 (wo·h) h - wo` carries the measure
  `4 (wo·h)⁺ dσ(h)` to `σ` (the half-vector Jacobian `dω_i = 4 (wo·h) dω_h`);
* `VisibleNormalIntegral σ n wo α`: `∫ D(n·h) (wo·h)⁺ dσ(h) = (n·wo + sqrt(α² + (1-α²)(n·wo)²)) / 2`
  (the Smith `Λ` identity, i.e. normalisation of the visible normal distribution).

Neither fact is proved here (the first needs the spherical-coordinate Jacobian of the reflection
map, the second the slope-plane integral of `P22`); `scripts/check-ggx-albedo.py` verifies both and
the bound numerically on the CPU. The theorem proves everything else: the pointwise bound
`F G2 / (4 n·wo) ≤ D G1 / (4 n·wo)`, the substitution, and the cancellation `G1 (n·wo + l)/(2 n·wo) = 1`.
-/
namespace MtlxSpec
open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- Mirror reflection of `wo` about the half vector `h`. -/
noncomputable def reflectAbout (wo h : V3) : V3 := (2 * (inner ℝ (wo) (h))) • h - wo

/-- Cosine-weighted response of the lobe at incident direction `wi`, from vectors. -/
noncomputable def lobeCos (alpha f0 f90 : ℝ) (n wo wi : V3) : ℝ :=
  lightRtGgxSpecular alpha ((inner ℝ (n) (wi + wo)) / ‖wi + wo‖) (inner ℝ (n) (wo)) (inner ℝ (n) (wi))
    ((inner ℝ (wo) (wi + wo)) / ‖wi + wo‖) f0 f90 * (inner ℝ (n) (wi))

/-- Directional albedo against the sphere measure `σ` (as an extended-real integral). -/
noncomputable def ggxAlbedo (σ : Measure V3) (alpha f0 f90 : ℝ) (n wo : V3) : ℝ≥0∞ :=
  ∫⁻ wi, ENNReal.ofReal (lobeCos alpha f0 f90 n wo wi) ∂σ

/-- Half-vector Jacobian of the reflection map: `dσ(wi) = 4 (wo·h)⁺ dσ(h)` under `wi = reflect h`. -/
def ReflectionPushforward (σ : Measure V3) (wo : V3) : Prop :=
  ∀ g : V3 → ℝ≥0∞, Measurable g →
    ∫⁻ wi, g wi ∂σ = ∫⁻ h, g (reflectAbout wo h) * ENNReal.ofReal (4 * max 0 (inner ℝ (wo) (h))) ∂σ

/-- Smith visible-normal normalisation for the isotropic GGX distribution. -/
def VisibleNormalIntegral (σ : Measure V3) (n wo : V3) (alpha : ℝ) : Prop :=
  ∫⁻ h, ENNReal.ofReal (lightRtGgxD alpha (inner ℝ (n) (h)) * max 0 (inner ℝ (wo) (h))) ∂σ =
    ENNReal.ofReal (((inner ℝ (n) (wo)) + Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * (inner ℝ (n) (wo)) ^ 2)) / 2)

theorem lightRtGgxD_measurable (alpha : ℝ) : Measurable (lightRtGgxD alpha) := by
  unfold lightRtGgxD
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  fun_prop

/-- Pointwise bound behind the albedo: the cosine-weighted lobe is at most `D G1 / (4 n·wo)`. -/
theorem lobeCos_le (alpha f0 f90 : ℝ) (n wo wi : V3) (hn : ‖n‖ = 1) (hwo : ‖wo‖ = 1)
    (hwi : ‖wi‖ = 1) (hnv : 0 < inner ℝ n wo) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90)
    (h90' : f90 ≤ 1) :
    lobeCos alpha f0 f90 n wo wi ≤
      lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) *
        lightRtGgxSmithG1 alpha (inner ℝ n wo) / (4 * inner ℝ n wo) := by
  set c := inner ℝ n wo with hc
  have hc1 : c ≤ 1 := by
    have := real_inner_le_norm n wo
    rw [hn, hwo] at this; linarith
  have hD := lightRtGgxD_nonneg alpha (inner ℝ n (wi + wo) / ‖wi + wo‖)
  have hG1 : 0 ≤ lightRtGgxSmithG1 alpha c := by
    unfold lightRtGgxSmithG1
    rw [if_neg (not_le.mpr hnv)]; positivity
  have hrhs : 0 ≤ lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) *
      lightRtGgxSmithG1 alpha c / (4 * c) := by positivity
  by_cases hl : inner ℝ n wi ≤ 0
  · have : lightRtGgxSpecular alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) c (inner ℝ n wi)
        (inner ℝ wo (wi + wo) / ‖wi + wo‖) f0 f90 = 0 := by
      simp [lightRtGgxSpecular, hl]
    unfold lobeCos
    rw [this]; simpa using hrhs
  · push_neg at hl
    have hl1 : inner ℝ n wi ≤ 1 := by
      have := real_inner_le_norm n wi
      rw [hn, hwi] at this; linarith
    obtain ⟨hF0, hF1⟩ := lightRtSchlick_bounds f0 f90 (inner ℝ wo (wi + wo) / ‖wi + wo‖) h0 h0' h90 h90'
    obtain ⟨hG0, hG1'⟩ := lightRtGgxSmithG2_bounds alpha c (inner ℝ n wi) hnv.le hc1 hl.le hl1
    have hG2 := lightRtGgxSmithG2_le_G1 alpha c (inner ℝ n wi) hnv hc1 hl hl1
    have hnot : ¬ (c ≤ 0 ∨ inner ℝ n wi ≤ 0) := by push_neg; exact ⟨hnv, hl⟩
    unfold lobeCos lightRtGgxSpecular
    rw [if_neg hnot]
    have hexpr : lightRtSchlick f0 f90 (inner ℝ wo (wi + wo) / ‖wi + wo‖) *
        lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) *
        lightRtGgxSmithG2 alpha c (inner ℝ n wi) / (4 * c * inner ℝ n wi) * inner ℝ n wi =
        (lightRtSchlick f0 f90 (inner ℝ wo (wi + wo) / ‖wi + wo‖) *
          lightRtGgxSmithG2 alpha c (inner ℝ n wi)) *
          (lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) / (4 * c)) := by
      field_simp
    rw [hexpr]
    have hb : 0 ≤ lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) / (4 * c) := by positivity
    calc _ ≤ (lightRtSchlick f0 f90 (inner ℝ wo (wi + wo) / ‖wi + wo‖) *
            lightRtGgxSmithG1 alpha c) *
          (lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) / (4 * c)) := by
          apply mul_le_mul_of_nonneg_right _ hb
          exact mul_le_mul_of_nonneg_left hG2 hF0
      _ ≤ 1 * lightRtGgxSmithG1 alpha c *
          (lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) / (4 * c)) := by
          apply mul_le_mul_of_nonneg_right _ hb
          exact mul_le_mul_of_nonneg_right hF1 hG1
      _ = _ := by ring

/-- Reflecting a unit half vector `h` about `wo` gives an incident direction whose half vector is
`h` again (when `wo·h > 0`). -/
theorem reflect_half (wo h n : V3) (hh : ‖h‖ = 1) (hp : 0 < inner ℝ wo h) :
    inner ℝ n (reflectAbout wo h + wo) / ‖reflectAbout wo h + wo‖ = inner ℝ n h := by
  have hsum : reflectAbout wo h + wo = (2 * inner ℝ wo h) • h := by
    unfold reflectAbout; abel
  rw [hsum, norm_smul, inner_smul_right, hh]
  have h2 : 0 < 2 * inner ℝ wo h := by linarith
  rw [Real.norm_eq_abs, abs_of_pos h2]
  field_simp

/-- **GGX albedo bound for any outgoing direction** `wo` above the surface, given the two sphere
facts `ReflectionPushforward` and `VisibleNormalIntegral`. -/
theorem ggxAlbedo_le_one (σ : Measure V3) (alpha f0 f90 : ℝ) (n wo : V3)
    (hn : ‖n‖ = 1) (hwo : ‖wo‖ = 1) (hnv : 0 < inner ℝ n wo) (hα : 0 < alpha)
    (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = 1)
    (hJ : ReflectionPushforward σ wo) (hV : VisibleNormalIntegral σ n wo alpha) :
    ggxAlbedo σ alpha f0 f90 n wo ≤ 1 := by
  set c := inner ℝ n wo with hc
  set G1 := lightRtGgxSmithG1 alpha c with hG1def
  set lo := Real.sqrt (alpha ^ 2 + (1 - alpha ^ 2) * c ^ 2) with hlo
  have hα2 : 0 ≤ alpha ^ 2 := sq_nonneg _
  have hc1 : c ≤ 1 := by
    have := real_inner_le_norm n wo
    rw [hn, hwo] at this; linarith
  have hlopos : 0 ≤ lo := Real.sqrt_nonneg _
  have hden : 0 < c + lo := by linarith
  have hG1val : G1 = 2 * c / (c + lo) := by
    rw [hG1def]; unfold lightRtGgxSmithG1; rw [if_neg (not_le.mpr hnv)]
  have hG1nn : 0 ≤ G1 := by rw [hG1val]; positivity
  let B : V3 → ℝ≥0∞ := fun wi =>
    ENNReal.ofReal (lightRtGgxD alpha (inner ℝ n (wi + wo) / ‖wi + wo‖) * G1 / (4 * c))
  have hBmeas : Measurable B := by
    apply ENNReal.measurable_ofReal.comp
    have hD := lightRtGgxD_measurable alpha
    have : Measurable (fun wi : V3 => inner ℝ n (wi + wo) / ‖wi + wo‖) := by fun_prop
    exact ((hD.comp this).mul_const G1).div_const (4 * c)
  -- step 1: pointwise domination
  have step1 : ggxAlbedo σ alpha f0 f90 n wo ≤ ∫⁻ wi, B wi ∂σ := by
    apply lintegral_mono_ae
    filter_upwards [hσ] with wi hwi
    exact ENNReal.ofReal_le_ofReal (lobeCos_le alpha f0 f90 n wo wi hn hwo hwi hnv h0 h0' h90 h90')
  -- step 2: change of variables to half vectors
  have step2 := hJ B hBmeas
  -- step 3: the integrand in half-vector form
  have step3 : ∫⁻ h, B (reflectAbout wo h) * ENNReal.ofReal (4 * max 0 (inner ℝ wo h)) ∂σ =
      ∫⁻ h, ENNReal.ofReal (G1 / c) *
        ENNReal.ofReal (lightRtGgxD alpha (inner ℝ n h) * max 0 (inner ℝ wo h)) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hσ] with h hh
    by_cases hp : 0 < inner ℝ wo h
    · simp only [B, reflect_half wo h n hh hp, max_eq_right hp.le]
      have hD := lightRtGgxD_nonneg alpha (inner ℝ n h)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · push_neg at hp
      simp [max_eq_left hp]
  have step4 : ∫⁻ h, ENNReal.ofReal (G1 / c) *
        ENNReal.ofReal (lightRtGgxD alpha (inner ℝ n h) * max 0 (inner ℝ wo h)) ∂σ =
      ENNReal.ofReal (G1 / c) * ENNReal.ofReal ((c + lo) / 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold VisibleNormalIntegral at hV
    rw [hV]
  have hone : ENNReal.ofReal (G1 / c) * ENNReal.ofReal ((c + lo) / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), hG1val]
    have : 2 * c / (c + lo) / c * ((c + lo) / 2) = 1 := by
      field_simp
    rw [this]; simp
  calc ggxAlbedo σ alpha f0 f90 n wo ≤ ∫⁻ wi, B wi ∂σ := step1
    _ = _ := step2
    _ = _ := step3
    _ = _ := step4
    _ = 1 := hone

end MtlxSpec
