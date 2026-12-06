import MtlxSpec.UnitPowerIntegral

/-! Final binary32 scaling of finite unit power, including a concrete global
roundoff reserve in normalized radial CDF measure. This is not an outgoing
BRDF/Jacobian/kernel reserve. Measurability remains explicit. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def scaleUnitF32 (factor power : Bits) : Bits := (mul factor (clampUnitF32 power)).bits

theorem scaleUnitF32_projected (factor power : Bits) :
    scaleUnitF32 factor (clampUnitF32 power)=scaleUnitF32 factor power := by
  simp only [scaleUnitF32,clampUnitF32_idempotent]

private theorem zero_finite : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zero_value : value (0:Bits)=0 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]

theorem scaleUnitF32_range (factor power : Bits) (hf : exponent factor<255)
    (hf0 : 0≤value factor) :
    exponent (scaleUnitF32 factor power)<255 ∧
      0≤value (scaleUnitF32 factor power) ∧ value (scaleUnitF32 factor power)≤value factor := by
  have hp := clampUnitF32_range power
  let band : Enclosure := ⟨0,factor⟩
  have hq : band.Contains ((value factor*value (clampUnitF32 power):Rat):ℝ) := by
    refine ⟨⟨zero_finite,hf⟩,?_,?_⟩
    · rw [zero_value,Rat.cast_zero]
      exact_mod_cast mul_nonneg hf0 hp.2.1
    · have hu := mul_le_mul_of_nonneg_left hp.2.2 hf0
      simp only [mul_one] at hu
      exact_mod_cast hu
  have h := band.roundRat_contains _ (sign factor != sign (clampUnitF32 power)) hq
  rw [← mul_of_finite factor (clampUnitF32 power) hf hp.1] at h
  refine ⟨h.1,?_,?_⟩
  · have hl := h.2.2.1
    simp only [band,zero_value,Rat.cast_zero] at hl
    exact_mod_cast hl
  · exact_mod_cast h.2.2.2

theorem scaleUnitF32_roundoff (factor power : Bits) (hf : exponent factor<255)
    (hf0 : 0≤value factor) :
    value (scaleUnitF32 factor power) ≤
      (1+pow2 (-24))*value factor*value (clampUnitF32 power)+pow2 (-150) := by
  have hp := clampUnitF32_range power
  have hq0 := mul_nonneg hf0 hp.2.1
  have hqu : value factor*value (clampUnitF32 power)≤magnitudeRat maxFinite := by
    have h : value factor*value (clampUnitF32 power)≤value factor := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2.2 hf0
    have hfbound := finite_abs_bound factor hf
    rw [abs_of_nonneg hf0] at hfbound
    simpa only [mul_one] using h.trans hfbound
  have hfinite : |value factor*value (clampUnitF32 power)|<magnitudeRat maxFinite+pow2 103 := by
    rw [abs_of_nonneg hq0]
    have hpos : 0<pow2 103 := by unfold pow2;positivity
    linarith
  have he := (mul_global_error factor (clampUnitF32 power) hf hp.1 hfinite).2
  rw [abs_of_nonneg hq0] at he
  have hu := (abs_le.mp he).2
  change value (mul factor (clampUnitF32 power)).bits≤_
  nlinarith

noncomputable def scaledPowerResponse (factor : Bits) (power : ℝ → Bits) (t : ℝ) : ℝ :=
  (value (scaleUnitF32 factor (power t)):ℝ)
noncomputable def unitPowerResponse (power : ℝ → Bits) (t : ℝ) : ℝ :=
  (value (clampUnitF32 (power t)):ℝ)

private theorem boundedWeighted_integrable (response : ℝ → ℝ) (hm : Measurable response)
    (bound : ℝ) (_hb : 0≤bound) (hr : ∀ t ∈ Icc (0:ℝ) 1, 0≤response t ∧ response t≤bound) :
    IntervalIntegrable (fun t => 2*t*response t) volume 0 1 := by
  apply (intervalIntegrable_const (c := 2*bound)).mono_fun'
    ((measurable_const.mul measurable_id).mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa using ht)
  have h := hr t ht'
  change ‖2*t*response t‖≤2*bound
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith [ht'.1]) h.1)]
  nlinarith [ht'.1,ht'.2]

theorem scaleUnitF32_integral_roundoff (factor : Bits) (power : ℝ → Bits)
    (hf : exponent factor<255) (hf0 : 0≤value factor)
    (hp : Measurable (unitPowerResponse power)) (hs : Measurable (scaledPowerResponse factor power)) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse factor power t) ≤
      (1+(pow2 (-24):ℝ))*(value factor:ℝ)*
        (∫ t in (0:ℝ)..1, 2*t*unitPowerResponse power t)+(pow2 (-150):ℝ) := by
  have hf0r : (0:ℝ)≤(value factor:ℝ) := by exact_mod_cast hf0
  have hunit (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      0≤unitPowerResponse power t ∧ unitPowerResponse power t≤1 := by
    have h := (clampUnitF32_range (power t)).2
    unfold unitPowerResponse
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hi := unitWeighted_integrable _ hp 0 1 zero_le_one le_rfl le_rfl hunit
  have hscaled := boundedWeighted_integrable _ hs _ hf0r (by
    intro t _
    have h := (scaleUnitF32_range factor (power t) hf hf0).2
    unfold scaledPowerResponse
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩)
  let c : ℝ := (1+(pow2 (-24):ℝ))*(value factor:ℝ)
  let d : ℝ := (pow2 (-150):ℝ)
  have hbase : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hright : IntervalIntegrable (fun t => c*(2*t*unitPowerResponse power t)+d*(2*t)) volume 0 1 :=
    (hi.const_mul c).add
      (hbase.const_mul d)
  have hmono := integral_mono_on zero_le_one hscaled hright (fun t ht => by
    have h : scaledPowerResponse factor power t≤c*unitPowerResponse power t+d := by
      have hx := scaleUnitF32_roundoff factor (power t) hf hf0
      dsimp only [scaledPowerResponse,unitPowerResponse,c,d]
      exact_mod_cast hx
    have hm := mul_le_mul_of_nonneg_left h (by linarith [ht.1] : 0≤2*t)
    nlinarith)
  have heq : (∫ t in (0:ℝ)..1, c*(2*t*unitPowerResponse power t)+d*(2*t))=
      c*(∫ t in (0:ℝ)..1, 2*t*unitPowerResponse power t)+d := by
    rw [intervalIntegral.integral_add (hi.const_mul c) (hbase.const_mul d),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have h2 : (∫ t in (0:ℝ)..1, 2*t)=1 := by
      rw [intervalIntegral.integral_const_mul,integral_id]
      norm_num
    rw [h2,mul_one]
  rw [heq] at hmono
  exact hmono

/-- A concrete reserve 2^-23 covers final scaling roundoff (including gradual
underflow), once the unrounded shared factor budgets the projected-power integral. -/
theorem scaleUnitF32_integral_budget (factor : Bits) (power : ℝ → Bits)
    (hf : exponent factor<255) (hf0 : 0≤value factor)
    (hp : Measurable (unitPowerResponse power)) (hs : Measurable (scaledPowerResponse factor power))
    (hbudget : (value factor:ℝ)*(∫ t in (0:ℝ)..1, 2*t*unitPowerResponse power t)≤1-(pow2 (-23):ℝ)) :
    (∫ t in (0:ℝ)..1, 2*t*scaledPowerResponse factor power t)≤1 := by
  have he := scaleUnitF32_integral_roundoff factor power hf hf0 hp hs
  have hu : (0:ℝ)≤1+(pow2 (-24):ℝ) := by norm_num [pow2]
  have hm := mul_le_mul_of_nonneg_left hbudget hu
  have hn : (1+(pow2 (-24):ℝ))*(1-(pow2 (-23):ℝ))+(pow2 (-150):ℝ)≤1 := by norm_num [pow2]
  nlinarith

end MtlxSpec.Certified
