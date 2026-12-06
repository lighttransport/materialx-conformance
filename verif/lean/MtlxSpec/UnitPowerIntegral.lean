import MtlxSpec.UnitPower

/-! Radial-CDF integral bounds for clamped finite power. Integrability follows
from measurability and the proved unit bound; unresolved cells have genuine
finite mass bounds. Input-map measurability and cell inclusion remain explicit. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem unitWeighted_integrable (power : ℝ → ℝ) (hp : Measurable power)
    (a b : ℝ) (hab : a≤b) (ha0 : 0≤a) (hb1 : b≤1)
    (hunit : ∀ t ∈ Icc a b, 0≤power t ∧ power t≤1) :
    IntervalIntegrable (fun t => 2*t*power t) volume a b := by
  apply (intervalIntegrable_const (c := (2:ℝ))).mono_fun'
    ((measurable_const.mul measurable_id).mul hp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using ht)
  have hu := hunit t ht'
  have ht0 : 0≤t := ha0.trans ht'.1
  have ht1 : t≤1 := ht'.2.trans hb1
  change ‖2*t*power t‖≤2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) hu.1)]
  nlinarith

theorem unitWeighted_integral_bounds (power : ℝ → ℝ) (hp : Measurable power)
    (a b lower upper : ℝ) (hab : a≤b) (ha0 : 0≤a) (hb1 : b≤1)
    (hunit : ∀ t ∈ Icc a b, 0≤power t ∧ power t≤1)
    (hbound : ∀ t ∈ Icc a b, lower≤power t ∧ power t≤upper) :
    (b^2-a^2)*lower ≤ (∫ t in a..b, 2*t*power t) ∧
      (∫ t in a..b, 2*t*power t) ≤ (b^2-a^2)*upper := by
  have hi := unitWeighted_integrable power hp a b hab ha0 hb1 hunit
  have hconstant (c : ℝ) : (∫ t in a..b, 2*t*c)=(b^2-a^2)*c := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  constructor
  · have h := integral_mono_on hab
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable a b) hi
      (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht).1 (by linarith [ht.1] : 0≤2*t))
    change (∫ t in a..b, 2*t*lower)≤(∫ t in a..b, 2*t*power t) at h
    rwa [hconstant] at h
  · have h := integral_mono_on hab hi
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable a b)
      (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht).2 (by linarith [ht.1] : 0≤2*t))
    change (∫ t in a..b, 2*t*power t)≤(∫ t in a..b, 2*t*upper) at h
    rwa [hconstant] at h

theorem unitWeighted_integral_fallback (power : ℝ → ℝ) (hp : Measurable power)
    (a b : ℝ) (hab : a≤b) (ha0 : 0≤a) (hb1 : b≤1)
    (hunit : ∀ t ∈ Icc a b, 0≤power t ∧ power t≤1) :
    0 ≤ (∫ t in a..b, 2*t*power t) ∧ (∫ t in a..b, 2*t*power t) ≤ b^2-a^2 := by
  simpa only [mul_zero,mul_one] using
    unitWeighted_integral_bounds power hp a b 0 1 hab ha0 hb1 hunit hunit

noncomputable def unitProgramPower (e : Expr) (env : ℝ → Nat → Bits) (t : ℝ) : ℝ :=
  (value (clampUnitF32 (e.f32 (env t))):ℝ)

theorem unitProgramPower_range (e : Expr) (env : ℝ → Nat → Bits) (t : ℝ) :
    0≤unitProgramPower e env t ∧ unitProgramPower e env t≤1 := by
  have h := (clampUnitF32_range (e.f32 (env t))).2
  unfold unitProgramPower
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem unitProgram_finite_fallback (e : Expr) (env : ℝ → Nat → Bits)
    (hp : Measurable (unitProgramPower e env))
    (a b : ℝ) (hab : a≤b) (ha0 : 0≤a) (hb1 : b≤1) :
    0 ≤ (∫ t in a..b, 2*t*unitProgramPower e env t) ∧
      (∫ t in a..b, 2*t*unitProgramPower e env t) ≤ b^2-a^2 :=
  unitWeighted_integral_fallback _ hp a b hab ha0 hb1 (fun t _ => unitProgramPower_range e env t)

/-- Accepted cells bound finite error including input perturbations; unresolved
cells use unitProgram_finite_fallback, rather than an unproved real-only cap. -/
theorem unitProgram_cell_integral_error (e : Expr) (box : Nat → Enclosure)
    (idealEnv : ℝ → Nat → ℝ) (floatEnv : ℝ → Nat → Bits)
    (a b : ℝ) (hab : a≤b) (ha0 : 0≤a) (hb1 : b≤1)
    (hiMeas : Measurable (fun t => e.real (idealEnv t)))
    (hfMeas : Measurable (unitProgramPower e floatEnv))
    (hunit : ∀ t ∈ Icc a b, 0≤e.real (idealEnv t) ∧ e.real (idealEnv t)≤1)
    (hfinite : ∀ t ∈ Icc a b, ∀ n, exponent (floatEnv t n)<255)
    (hi : ∀ t ∈ Icc a b, ∀ n, (box n).Contains (idealEnv t n))
    (hf : ∀ t ∈ Icc a b, ∀ n, (box n).Contains (value (floatEnv t n):ℝ))
    (out : Enclosure) (hc : e.programRange box=some out) :
    |(∫ t in a..b, 2*t*unitProgramPower e floatEnv t)-
       (∫ t in a..b, 2*t*e.real (idealEnv t))| ≤
      (b^2-a^2)*(min 1 (value out.upper:ℝ)-max 0 (value out.lower:ℝ)) := by
  let lower := max 0 (value out.lower:ℝ)
  let upper := min 1 (value out.upper:ℝ)
  have hreal (t : ℝ) (ht : t ∈ Icc a b) := e.programRange_sound box (idealEnv t) (hi t ht) out hc
  have hfloat (t : ℝ) (ht : t ∈ Icc a b) :
      out.Contains (unitProgramPower e floatEnv t) := by
    have hraw := e.programRange_f32_sound box (floatEnv t) (hfinite t ht) (hf t ht) out hc
    exact clampUnitF32_contains _ _ out hraw.1 (hunit t ht) hraw.2 (hreal t ht)
  have hiBound (t : ℝ) (ht : t ∈ Icc a b) : lower≤e.real (idealEnv t) ∧ e.real (idealEnv t)≤upper :=
    ⟨max_le (hunit t ht).1 (hreal t ht).2.1,le_min (hunit t ht).2 (hreal t ht).2.2⟩
  have hfBound (t : ℝ) (ht : t ∈ Icc a b) :
      lower≤unitProgramPower e floatEnv t ∧ unitProgramPower e floatEnv t≤upper :=
    ⟨max_le (unitProgramPower_range e floatEnv t).1 (hfloat t ht).2.1,
      le_min (unitProgramPower_range e floatEnv t).2 (hfloat t ht).2.2⟩
  have hri := unitWeighted_integral_bounds _ hiMeas a b lower upper hab ha0 hb1 hunit hiBound
  have hfi := unitWeighted_integral_bounds _ hfMeas a b lower upper hab ha0 hb1
    (fun t _ => unitProgramPower_range e floatEnv t) hfBound
  rw [abs_le]
  change -((b^2-a^2)*(upper-lower)) ≤ _ ∧ _ ≤ (b^2-a^2)*(upper-lower)
  constructor <;> nlinarith [hri.1,hri.2,hfi.1,hfi.2]

end MtlxSpec.Certified
