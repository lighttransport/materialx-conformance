import MtlxSpec.Energy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# GGX specular albedo for every view direction, in projected-disc coordinates

SPEC: MaterialX.PBRSpec.md L319-330, L1111-1165
Parametrise the incident direction `wi` of the upper hemisphere by its projection `(x, y)` on the
unit disc, `wi = (x, y, sqrt(1 - x² - y²))`; the projected solid angle is `cos θi dω_i = dx dy`.
For the outgoing direction `wo = (s, 0, c)` (`s² + c² = 1`, `c > 0`; the lobe is isotropic about
the normal, so the azimuth of `wo` is immaterial) the directional albedo is
`∫_{x²+y²<1} f(wi, wo) dx dy`. This module proves it is at most 1, unconditionally, by the
change of variables `(x, y) ↦ q = ((x + s)/(w + c), y/(w + c))` to the slope plane of the half
vector, whose Jacobian is `(1 + s x + c w) / (w (w + c)³)`, and the closed-form slope-plane
integral `∫ P22(|q|) (c + s q₁)⁺ dq = (c + sqrt(α² + (1-α²)c²)) / 2`.
-/
namespace MtlxSpec
open MeasureTheory Real Set Filter Topology
open scoped ENNReal

/-- Improper FTC for a nonnegative derivative on the whole line, as an extended-real integral. -/
theorem lintegral_ofReal_of_hasDerivAt_univ (F f' : ℝ → ℝ) (m n : ℝ)
    (hd : ∀ x, HasDerivAt F (f' x) x) (hnn : ∀ x, 0 ≤ f' x)
    (hbot : Tendsto F atBot (𝓝 m)) (htop : Tendsto F atTop (𝓝 n)) :
    ∫⁻ x, ENNReal.ofReal (f' x) = ENNReal.ofReal (n - m) := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hint : Integrable f' := by
    refine integrable_of_intervalIntegral_norm_tendsto (n - m) (a := fun i : ℕ => -(i : ℝ))
      (b := fun i : ℕ => (i : ℝ)) (l := atTop) (fun i => ?_) ?_ ?_ ?_
    · exact intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn
        (fun y _ => hd y) (fun y _ => hnn y)
    · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · exact tendsto_natCast_atTop_atTop
    · have : (fun i : ℕ => ∫ x in (-(i : ℝ))..(i : ℝ), ‖f' x‖) =ᶠ[atTop]
          fun i : ℕ => F i - F (-(i : ℝ)) := by
        filter_upwards with i
        have hle : -(i : ℝ) ≤ i := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
        calc ∫ x in (-(i : ℝ))..(i : ℝ), ‖f' x‖ = ∫ x in (-(i : ℝ))..(i : ℝ), f' x := by
              apply intervalIntegral.integral_congr
              intro x _; simp [abs_of_nonneg (hnn x)]
          _ = F i - F (-(i : ℝ)) := by
              apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
              exact intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn
                (fun y _ => hd y) (fun y _ => hnn y)
      refine Tendsto.congr' this.symm ?_
      exact (htop.comp tendsto_natCast_atTop_atTop).sub
        (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    integral_of_hasDerivAt_of_tendsto hd hint hbot htop]

/-- `x / (2 m² (m² + x²))` vanishes along any filter on which `|x| → ∞`. -/
theorem tendsto_x_div_two_sq (m : ℝ) (hm : 0 < m) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x : ℝ => x / (2 * m ^ 2 * (m ^ 2 + x ^ 2))) l (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => 1 / (2 * m ^ 2) * (|x|)⁻¹) l (𝓝 0) := by
    have h := (hl.inv_tendsto_atTop).const_mul (1 / (2 * m ^ 2))
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hl.eventually_ge_atTop 1] with x hx
  have hx0 : 0 < |x| := by linarith
  have hxx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * m ^ 2 * (m ^ 2 + x ^ 2))]
  rw [div_le_iff₀ (by positivity)]
  have : 1 / (2 * m ^ 2) * |x|⁻¹ * (2 * m ^ 2 * (m ^ 2 + x ^ 2)) = (m ^ 2 + x ^ 2) / |x| := by
    field_simp
  rw [this, le_div_iff₀ hx0]
  nlinarith [sq_nonneg m, mul_pos hm hm]

/-- `∫_ℝ dx / (m² + x²)² = π / (2 m³)`. -/
theorem lintegral_inv_sq_sq (m : ℝ) (hm : 0 < m) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (m ^ 2 + x ^ 2) ^ 2) = ENNReal.ofReal (π / (2 * m ^ 3)) := by
  let F : ℝ → ℝ := fun x => x / (2 * m ^ 2 * (m ^ 2 + x ^ 2)) + arctan (x / m) / (2 * m ^ 3)
  have hF : ∀ x, HasDerivAt F (1 / (m ^ 2 + x ^ 2) ^ 2) x := by
    intro x
    have hd : (m ^ 2 + x ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * m ^ 2 * (m ^ 2 + x ^ 2)))
        ((1 * (2 * m ^ 2 * (m ^ 2 + x ^ 2)) - x * (2 * m ^ 2 * (2 * x))) /
          (2 * m ^ 2 * (m ^ 2 + x ^ 2)) ^ 2) x := by
      apply HasDerivAt.div (hasDerivAt_id x)
      · have := ((hasDerivAt_pow 2 x).const_add (m ^ 2)).const_mul (2 * m ^ 2)
        simpa using this
      · positivity
    have h2 : HasDerivAt (fun x : ℝ => arctan (x / m) / (2 * m ^ 3))
        ((1 / (1 + (x / m) ^ 2) * (1 / m)) / (2 * m ^ 3)) x := by
      have := (((hasDerivAt_id x).div_const m).arctan).div_const (2 * m ^ 3)
      simpa using this
    convert h1.add h2 using 1
    field_simp
    ring
  have hbot : Tendsto F atBot (𝓝 (-(π / (4 * m ^ 3)))) := by
    have h1 := tendsto_x_div_two_sq m hm atBot tendsto_abs_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => arctan (x / m) / (2 * m ^ 3)) atBot
        (𝓝 (-(π / 2) / (2 * m ^ 3))) :=
      (((tendsto_arctan_atBot).mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hm)).div_const _
    have := h1.add h2
    convert this using 2
    field_simp
    ring
  have htop : Tendsto F atTop (𝓝 (π / (4 * m ^ 3))) := by
    have h1 := tendsto_x_div_two_sq m hm atTop tendsto_abs_atTop_atTop
    have h2 : Tendsto (fun x : ℝ => arctan (x / m) / (2 * m ^ 3)) atTop
        (𝓝 ((π / 2) / (2 * m ^ 3))) :=
      (((tendsto_arctan_atTop).mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hm)).div_const _
    have := h1.add h2
    convert this using 2
    field_simp
    ring
  rw [lintegral_ofReal_of_hasDerivAt_univ F _ _ _ hF (fun x => by positivity) hbot htop]
  congr 1
  field_simp
  ring

theorem tendsto_div_sqrt_atTop (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => x / Real.sqrt (a ^ 2 + x ^ 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x : ℝ => 1 / Real.sqrt (1 + a ^ 2 * (x⁻¹) ^ 2)) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 + a ^ 2 * (x⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using (((h0.pow 2).const_mul (a ^ 2)).const_add 1)
    have h2 : Tendsto (fun x : ℝ => Real.sqrt (1 + a ^ 2 * (x⁻¹) ^ 2)) atTop (𝓝 1) := by
      simpa using this.sqrt
    have h3 := h2.inv₀ (by simp)
    simpa [one_div] using h3
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have : Real.sqrt (a ^ 2 + x ^ 2) = x * Real.sqrt (1 + a ^ 2 * (x⁻¹) ^ 2) := by
    rw [show a ^ 2 + x ^ 2 = x ^ 2 * (1 + a ^ 2 * (x⁻¹) ^ 2) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
  rw [this]
  have hs : 0 < Real.sqrt (1 + a ^ 2 * (x⁻¹) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem tendsto_div_sqrt_atBot (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => x / Real.sqrt (a ^ 2 + x ^ 2)) atBot (𝓝 (-1)) := by
  have h := (tendsto_div_sqrt_atTop a ha).comp tendsto_neg_atBot_atTop
  have h' := h.neg
  refine h'.congr ?_
  intro x
  simp [Function.comp, neg_sq, neg_div]

theorem tendsto_inv_sqrt_cocompact (a : ℝ) (ha : 0 < a) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x : ℝ => 1 / Real.sqrt (a ^ 2 + x ^ 2)) l (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => (|x|)⁻¹) l (𝓝 0) := hl.inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hb
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  have : |x| ≤ Real.sqrt (a ^ 2 + x ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs x, sq_nonneg a]
  rw [one_div]
  exact inv_anti₀ hx this

/-- Antiderivative of the clipped slope marginal: `H(a) = (c a - s α²) / (2 sqrt(α² + a²))`. -/
noncomputable def slopeH (α s c a : ℝ) : ℝ := (c * a - s * α ^ 2) / (2 * Real.sqrt (α ^ 2 + a ^ 2))

theorem slopeH_hasDerivAt (α s c a : ℝ) (hα : 0 < α) :
    HasDerivAt (slopeH α s c) (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * (c + s * a)) a := by
  have hm : 0 < Real.sqrt (α ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm2 : Real.sqrt (α ^ 2 + a ^ 2) ^ 2 = α ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (α ^ 2 + x ^ 2))
      ((2 * a) / (2 * Real.sqrt (α ^ 2 + a ^ 2))) a := by
    have := ((hasDerivAt_pow 2 a).const_add (α ^ 2)).sqrt (by positivity)
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => c * x - s * α ^ 2) c a := by
    simpa using ((hasDerivAt_id a).const_mul c).sub_const (s * α ^ 2)
  have h3 := h2.div (h1.const_mul 2) (by positivity)
  have hf : slopeH α s c = (fun x : ℝ => c * x - s * α ^ 2) / fun y : ℝ => 2 * Real.sqrt (α ^ 2 + y ^ 2) := by
    funext x; rfl
  rw [hf]
  refine h3.congr_deriv ?_
  field_simp
  linear_combination c * hm2

/-- The clipped marginal integrates to `(c + lo) / 2`, with `lo = sqrt(α² + (1-α²) c²)`. -/
theorem lintegral_slope_marginal (α s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    ∫⁻ a : ℝ, ENNReal.ofReal (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * max 0 (c + s * a)) =
      ENNReal.ofReal ((c + Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2)) / 2) := by
  have hnn : ∀ a : ℝ, 0 ≤ α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) := fun a => by positivity
  have hlo2 : Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2) ^ 2 = α ^ 2 * s ^ 2 + c ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg α, sq_nonneg c, sq_nonneg s, mul_nonneg (sq_nonneg α) (sq_nonneg s)])]
    nlinarith [hsc]
  set lo := Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2) with hlo
  have hlopos : 0 < lo := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg α, sq_nonneg c, sq_nonneg s, mul_pos hc hc, mul_nonneg (sq_nonneg α) (sq_nonneg s)]
  have hlim_top : Tendsto (slopeH α s c) atTop (𝓝 (c / 2)) := by
    have e1 := (tendsto_div_sqrt_atTop α hα).const_mul (c / 2)
    have e2 := (tendsto_inv_sqrt_cocompact α hα atTop tendsto_abs_atTop_atTop).const_mul (s * α ^ 2 / 2)
    have e := e1.sub e2
    have hl : c / 2 * 1 - s * α ^ 2 / 2 * 0 = c / 2 := by ring
    rw [hl] at e
    refine e.congr (fun a => ?_)
    unfold slopeH
    have hm : 0 < Real.sqrt (α ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [one_div]
    field_simp
  rcases hs.eq_or_lt with hs0 | hspos
  · -- s = 0, c = 1: the integrand is nonnegative everywhere
    subst hs0
    have hc1 : c = 1 := by nlinarith [hsc]
    subst hc1
    have hlim_bot : Tendsto (slopeH α 0 1) atBot (𝓝 (-(1 / 2))) := by
      have e1 := (tendsto_div_sqrt_atBot α hα).const_mul (1 / 2)
      have hl : 1 / 2 * (-1 : ℝ) = -(1 / 2) := by norm_num
      rw [hl] at e1
      refine e1.congr (fun a => ?_)
      unfold slopeH
      have hm : 0 < Real.sqrt (α ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp
      ring
    have := lintegral_ofReal_of_hasDerivAt_univ (slopeH α 0 1)
      (fun a => α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * (1 + 0 * a)) (-(1 / 2)) (1 / 2)
      (fun a => slopeH_hasDerivAt α 0 1 a hα) (fun a => by have := hnn a; simpa using this) hlim_bot
      (by simpa using hlim_top)
    have hlo1 : lo = 1 := by
      rw [hlo]; simp
    rw [hlo1]
    have e : (1 / 2 : ℝ) - -(1 / 2) = (1 + 1) / 2 := by norm_num
    rw [e] at this
    rw [← this]
    congr 1
    funext a
    simp
  · -- s > 0: clip at x0 = -c / s
    set x0 : ℝ := -c / s with hx0
    have hpos : ∀ a, x0 < a → 0 < c + s * a := by
      intro a ha
      have : -c < s * a := by
        have := mul_lt_mul_of_pos_left ha hspos
        rw [hx0] at this; field_simp at this; linarith
      linarith
    have hneg : ∀ a, a ≤ x0 → c + s * a ≤ 0 := by
      intro a ha
      have := mul_le_mul_of_nonneg_left ha hspos.le
      rw [hx0] at this; field_simp at this; linarith
    have hind : ∫⁻ a : ℝ, ENNReal.ofReal (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * max 0 (c + s * a)) =
        ∫⁻ a in Ioi x0, ENNReal.ofReal (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * (c + s * a)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro a
      by_cases ha : x0 < a
      · simp [Set.indicator_of_mem (show a ∈ Ioi x0 from ha), max_eq_right (hpos a ha).le]
      · have := hneg a (not_lt.mp ha)
        simp [Set.indicator_of_notMem (show a ∉ Ioi x0 from ha), max_eq_left this]
    rw [hind]
    have hd : ∀ a ∈ Ici x0, HasDerivAt (slopeH α s c)
        (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * (c + s * a)) a :=
      fun a _ => slopeH_hasDerivAt α s c a hα
    have hnn' : ∀ a ∈ Ioi x0, 0 ≤ α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3) * (c + s * a) :=
      fun a ha => mul_nonneg (hnn a) (hpos a ha).le
    have hint := integrableOn_Ioi_deriv_of_nonneg' hd hnn' hlim_top
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn' hlim_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn')), hval]
    congr 1
    -- H(x0) = -lo / 2
    have hx0sq : α ^ 2 + x0 ^ 2 = (lo / s) ^ 2 := by
      rw [hx0, div_pow lo s 2, hlo2]
      field_simp
    have hm0 : Real.sqrt (α ^ 2 + x0 ^ 2) = lo / s := by
      rw [hx0sq]; exact Real.sqrt_sq (by positivity)
    have : slopeH α s c x0 = -(lo / 2) := by
      unfold slopeH
      rw [hm0, hx0]
      field_simp
      nlinarith [hlo2]
    rw [this]; ring

/-- The slope-plane integral behind the Smith visible-normal identity:
`∫_{ℝ²} P22(|q|) (c + s q₁)⁺ dq = (c + sqrt(α² + (1-α²)c²)) / 2`, with
`P22(q) = α² / (π (α² + |q|²)²)`. -/
theorem lintegral_slope_plane (α s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
        (α ^ 2 / (π * (α ^ 2 + q.1 ^ 2 + q.2 ^ 2) ^ 2) * max 0 (c + s * q.1)) =
      ENNReal.ofReal ((c + Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2)) / 2) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (by
    apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    fun_prop)]
  rw [← lintegral_slope_marginal α s c hα hs hc hsc]
  apply lintegral_congr
  intro a
  have hm : 0 < α ^ 2 + a ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (α ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hm
  have hm2 : Real.sqrt (α ^ 2 + a ^ 2) ^ 2 = α ^ 2 + a ^ 2 := Real.sq_sqrt hm.le
  have hrw : ∀ b : ℝ, ENNReal.ofReal (α ^ 2 / (π * (α ^ 2 + a ^ 2 + b ^ 2) ^ 2) * max 0 (c + s * a)) =
      ENNReal.ofReal (max 0 (c + s * a)) *
        ENNReal.ofReal (α ^ 2 / π * (1 / (Real.sqrt (α ^ 2 + a ^ 2) ^ 2 + b ^ 2) ^ 2)) := by
    intro b
    rw [← ENNReal.ofReal_mul (le_max_left _ _), hm2]
    congr 1
    field_simp
  simp_rw [hrw]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hinner : ∫⁻ b : ℝ, ENNReal.ofReal (α ^ 2 / π * (1 / (Real.sqrt (α ^ 2 + a ^ 2) ^ 2 + b ^ 2) ^ 2)) =
      ENNReal.ofReal (α ^ 2 / (2 * Real.sqrt (α ^ 2 + a ^ 2) ^ 3)) := by
    have hK : 0 ≤ α ^ 2 / π := by positivity
    simp_rw [ENNReal.ofReal_mul hK]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show (fun x : ℝ => ENNReal.ofReal (1 / (Real.sqrt (α ^ 2 + a ^ 2) ^ 2 + x ^ 2) ^ 2)) =
        (fun x : ℝ => ENNReal.ofReal (1 / (Real.sqrt (α ^ 2 + a ^ 2) ^ 2 + x ^ 2) ^ 2)) from rfl,
      lintegral_inv_sq_sq _ hsq, ← ENNReal.ofReal_mul hK]
    congr 1
    field_simp
  rw [hinner, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

/-! ### Slope-plane change of variables -/

/-- `w = sqrt(1 - x² - y²)`, the height of the incident direction above the disc point. -/
noncomputable def hgt (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)

/-- Open unit disc. -/
def discU : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem measurableSet_discU : MeasurableSet discU :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

theorem hgt_pos (p : ℝ × ℝ) (hp : p ∈ discU) : 0 < hgt p :=
  Real.sqrt_pos.mpr (by simp only [discU, mem_setOf_eq] at hp; linarith)

theorem hgt_sq (p : ℝ × ℝ) (hp : p ∈ discU) : hgt p ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 :=
  Real.sq_sqrt (by simp only [discU, mem_setOf_eq] at hp; linarith)

theorem hgt_hasFDerivAt (p : ℝ × ℝ) (hp : p ∈ discU) :
    HasFDerivAt hgt ((-p.1 / hgt p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-p.2 / hgt p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hw := hgt_pos p hp
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2)
      ((-(2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have a := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2)
    have b := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
    have := ((hasFDerivAt_const (1:ℝ) p).sub a).sub b
    convert this using 1
    ext v <;> simp <;> ring
  have h2 := h1.sqrt (by have := hgt_sq p hp; nlinarith [hw])
  have h3 : HasFDerivAt hgt ((1 / (2 * Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))) •
      ((-(2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := h2
  refine h3.congr_fderiv ?_
  have hw' : Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) = hgt p := rfl
  rw [hw']
  ext v
  · simp; field_simp
  · simp; field_simp

/-- Slope of the half vector between `wi = (x, y, w)` and `wo = (s, 0, c)`. -/
noncomputable def qmap (s c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + s) / (hgt p + c), p.2 / (hgt p + c))

/-- Derivative matrix of `qmap` (entries `A B; C D`). -/
noncomputable def fq (s c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1 / (hgt p + c) + (p.1 + s) * p.1 / (hgt p * (hgt p + c) ^ 2),
       (p.1 + s) * p.2 / (hgt p * (hgt p + c) ^ 2);
       p.2 * p.1 / (hgt p * (hgt p + c) ^ 2),
       1 / (hgt p + c) + p.2 * p.2 / (hgt p * (hgt p + c) ^ 2)]).toContinuousLinearMap

theorem qmap_hasFDerivAt (s c : ℝ) (hc : 0 < c) (p : ℝ × ℝ) (hp : p ∈ discU) :
    HasFDerivAt (qmap s c) (fq s c p) p := by
  have hw := hgt_pos p hp
  have hne : hgt p + c ≠ 0 := by positivity
  have hW := (hgt_hasFDerivAt p hp).add_const c
  have hr : HasFDerivAt (fun p : ℝ × ℝ => (hgt p + c)⁻¹)
      ((-((hgt p + c) ^ 2)⁻¹) • ((-p.1 / hgt p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.2 / hgt p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hW
  have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1 + s) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const s
  have hy : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h1 := hx.mul hr
  have h2 := hy.mul hr
  have h := h1.prodMk h2
  unfold fq
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hq : qmap s c = fun p : ℝ × ℝ => ((p.1 + s) * (hgt p + c)⁻¹, p.2 * (hgt p + c)⁻¹) := by
    funext p; simp [qmap, div_eq_mul_inv]
  rw [hq]
  refine h.congr_fderiv ?_
  ext v <;> simp <;> field_simp <;> ring

theorem det_fq (s c : ℝ) (hc : 0 < c) (p : ℝ × ℝ) (hp : p ∈ discU) :
    (fq s c p).det = (1 + s * p.1 + c * hgt p) / (hgt p * (hgt p + c) ^ 3) := by
  have hw := hgt_pos p hp
  have hsq := hgt_sq p hp
  have hne : hgt p + c ≠ 0 := by positivity
  unfold fq
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  field_simp
  linear_combination (hgt p * (hgt p + c)) * hsq

/-- Recover the disc point from the half-vector slopes (reflection of `wo` about `h`). -/
noncomputable def qinv (s c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (s * q.1 + c) * q.1 / (1 + q.1 ^ 2 + q.2 ^ 2) - s,
   2 * (s * q.1 + c) * q.2 / (1 + q.1 ^ 2 + q.2 ^ 2))

theorem qinv_qmap (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) (p : ℝ × ℝ) (hp : p ∈ discU) :
    qinv s c (qmap s c p) = p := by
  have hw := hgt_pos p hp
  have hsq := hgt_sq p hp
  have hne : hgt p + c ≠ 0 := by positivity
  have hT : 0 < 1 + s * p.1 + c * hgt p := by
    nlinarith [sq_nonneg (s + p.1), sq_nonneg p.2, mul_pos hc hw, sq_nonneg (hgt p + c)]
  obtain ⟨T, hTdef⟩ : ∃ T, T = 1 + s * p.1 + c * hgt p := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hTdef]; exact hT
  have hTne : T ≠ 0 := hTpos.ne'
  have hden : 1 + ((p.1 + s) / (hgt p + c)) ^ 2 + (p.2 / (hgt p + c)) ^ 2 =
      2 * T / (hgt p + c) ^ 2 := by
    rw [hTdef]
    field_simp
    linear_combination hsq + hsc
  have hsq1 : s * ((p.1 + s) / (hgt p + c)) + c = T / (hgt p + c) := by
    rw [hTdef]
    field_simp
    linear_combination hsc
  unfold qinv qmap
  simp only
  rw [hsq1, hden]
  ext
  · field_simp
    ring
  · field_simp

/-- `T = 1 + s x + c w = |wi + wo|² / 2`. -/
noncomputable def Tfun (s c : ℝ) (p : ℝ × ℝ) : ℝ := 1 + s * p.1 + c * hgt p

/-- Cosine between the normal and the half vector, `(w + c) / |wi + wo|`. -/
noncomputable def nhfun (s c : ℝ) (p : ℝ × ℝ) : ℝ := (hgt p + c) / Real.sqrt (2 * Tfun s c p)

theorem Tfun_pos (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) (hs : 0 ≤ s) (p : ℝ × ℝ)
    (hp : p ∈ discU) : 0 < Tfun s c p := by
  have hw := hgt_pos p hp
  have hsq := hgt_sq p hp
  unfold Tfun
  nlinarith [sq_nonneg (s + p.1), sq_nonneg p.2, mul_pos hc hw, sq_nonneg (hgt p + c)]

theorem nhfun_sq (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) (hs : 0 ≤ s) (p : ℝ × ℝ)
    (hp : p ∈ discU) : nhfun s c p ^ 2 = (hgt p + c) ^ 2 / (2 * Tfun s c p) := by
  have hT := Tfun_pos s c hsc hc hs p hp
  unfold nhfun
  rw [div_pow, Real.sq_sqrt (by positivity)]

theorem nhfun_pos (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) (hs : 0 ≤ s) (p : ℝ × ℝ)
    (hp : p ∈ discU) : 0 < nhfun s c p := by
  have hT := Tfun_pos s c hsc hc hs p hp
  have hw := hgt_pos p hp
  unfold nhfun
  positivity

/-- The key weight identity: `D(n·h) / w = 4 |det Dq| P22(|q|) (c + s q₁)`. -/
theorem weight_identity (α s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1)
    (p : ℝ × ℝ) (hp : p ∈ discU) :
    lightRtGgxD α (nhfun s c p) / hgt p =
      4 * ((fq s c p).det) *
        (α ^ 2 / (π * (α ^ 2 + (qmap s c p).1 ^ 2 + (qmap s c p).2 ^ 2) ^ 2) *
          max 0 (c + s * (qmap s c p).1)) := by
  have hw := hgt_pos p hp
  have hsq := hgt_sq p hp
  have hT := Tfun_pos s c hsc hc hs p hp
  have hne : hgt p + c ≠ 0 := by positivity
  have hTdef : Tfun s c p = 1 + s * p.1 + c * hgt p := rfl
  obtain ⟨T, hTT⟩ : ∃ T, T = Tfun s c p := ⟨_, rfl⟩
  rw [← hTT] at hT
  have hTne : T ≠ 0 := hT.ne'
  have hTdef' : T = 1 + s * p.1 + c * hgt p := by rw [hTT, hTdef]
  have hden : 1 + ((p.1 + s) / (hgt p + c)) ^ 2 + (p.2 / (hgt p + c)) ^ 2 = 2 * T / (hgt p + c) ^ 2 := by
    rw [hTdef']; field_simp; linear_combination hsq + hsc
  have hsq1 : s * ((p.1 + s) / (hgt p + c)) + c = T / (hgt p + c) := by
    rw [hTdef']; field_simp; linear_combination hsc
  have hmax : max 0 (c + s * (qmap s c p).1) = T / (hgt p + c) := by
    have : c + s * (qmap s c p).1 = T / (hgt p + c) := by
      unfold qmap; simp only; linarith [hsq1]
    rw [this]; exact max_eq_right (by positivity)
  have hnh2 : nhfun s c p ^ 2 = (hgt p + c) ^ 2 / (2 * T) := by
    rw [nhfun_sq s c hsc hc hs p hp, hTT]
  have hnhpos := nhfun_pos s c hsc hc hs p hp
  rw [lightRtGgxD_of_pos α _ hnhpos, hmax, det_fq s c hc p hp, hnh2]
  have hq2 : α ^ 2 + (qmap s c p).1 ^ 2 + (qmap s c p).2 ^ 2 =
      ((α ^ 2 - 1) * (hgt p + c) ^ 2 + 2 * T) / (hgt p + c) ^ 2 := by
    unfold qmap; simp only
    have : α ^ 2 + ((p.1 + s) / (hgt p + c)) ^ 2 + (p.2 / (hgt p + c)) ^ 2 =
        (α ^ 2 - 1) + (1 + ((p.1 + s) / (hgt p + c)) ^ 2 + (p.2 / (hgt p + c)) ^ 2) := by ring
    rw [this, hden]; field_simp
  rw [hq2, ← hTdef']
  have hZ : 0 < (α ^ 2 - 1) * (hgt p + c) ^ 2 + 2 * T := by
    have h1 : 0 < α ^ 2 + (qmap s c p).1 ^ 2 + (qmap s c p).2 ^ 2 := by positivity
    rw [hq2] at h1
    have := (div_pos_iff_of_pos_right (by positivity : 0 < (hgt p + c) ^ 2)).1 h1
    exact this
  field_simp
  ring

theorem injOn_qmap (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) : InjOn (qmap s c) discU := by
  intro p hp p' hp' h
  have a := qinv_qmap s c hsc hc p hp
  have b := qinv_qmap s c hsc hc p' hp'
  rw [← a, ← b, h]

/-- `∫_{disc} D(n·h)/w = ∫ 4 P22 (c + s q₁)⁺ dq` over the image, hence at most `2 (c + lo)`. -/
theorem half_vector_bound (α s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    ∫⁻ p in discU, ENNReal.ofReal (lightRtGgxD α (nhfun s c p) / hgt p) ≤
      4 * ENNReal.ofReal ((c + Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2)) / 2) := by
  set g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal
    (α ^ 2 / (π * (α ^ 2 + q.1 ^ 2 + q.2 ^ 2) ^ 2) * max 0 (c + s * q.1)) with hg
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ))) (f := qmap s c)
    (f' := fq s c) measurableSet_discU
    (fun p hp => (qmap_hasFDerivAt s c hc p hp).hasFDerivWithinAt) (injOn_qmap s c hsc hc) g
  have hpt : ∫⁻ p in discU, ENNReal.ofReal (lightRtGgxD α (nhfun s c p) / hgt p) =
      4 * ∫⁻ p in discU, ENNReal.ofReal |(fq s c p).det| * g (qmap s c p) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply setLIntegral_congr_fun measurableSet_discU
    intro p hp
    dsimp only
    have hw := hgt_pos p hp
    have hT := Tfun_pos s c hsc hc hs p hp
    have hdet : 0 < (fq s c p).det := by
      rw [det_fq s c hc p hp]; unfold Tfun at hT; positivity
    rw [weight_identity α s c hα hs hc hsc p hp, abs_of_pos hdet]
    have hP : 0 ≤ α ^ 2 / (π * (α ^ 2 + (qmap s c p).1 ^ 2 + (qmap s c p).2 ^ 2) ^ 2) *
        max 0 (c + s * (qmap s c p).1) := by positivity
    have hgp : g (qmap s c p) = ENNReal.ofReal
        (α ^ 2 / (π * (α ^ 2 + (qmap s c p).1 ^ 2 + (qmap s c p).2 ^ 2) ^ 2) *
          max 0 (c + s * (qmap s c p).1)) := rfl
    rw [hgp, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4 * (fq s c p).det),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    ring
  rw [hpt, ← hcov]
  gcongr
  calc ∫⁻ q in qmap s c '' discU, g q ≤ ∫⁻ q, g q := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [hg]
      exact lintegral_slope_plane α s c hα hs hc hsc

/-- Response of LightRT's isotropic GGX specular lobe at the disc point `p`, with `wo = (s, 0, c)`,
`wi = (x, y, w)`, `n·h = (w + c) / |wi + wo|`, `v·h = |wi + wo| / 2` and `|wi + wo|² = 2 T`. -/
noncomputable def lobeDisc (α f0 f90 s c : ℝ) (p : ℝ × ℝ) : ℝ :=
  lightRtGgxSpecular α (nhfun s c p) c (hgt p) (Real.sqrt (2 * Tfun s c p) / 2) f0 f90

theorem lobeDisc_le (α f0 f90 s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1)
    (p : ℝ × ℝ) (hp : p ∈ discU) :
    lobeDisc α f0 f90 s c p ≤
      lightRtGgxD α (nhfun s c p) * lightRtGgxSmithG1 α c / (4 * c * hgt p) := by
  have hw := hgt_pos p hp
  have hsq := hgt_sq p hp
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hw1 : hgt p ≤ 1 := by
    simp only [discU, mem_setOf_eq] at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hD := lightRtGgxD_nonneg α (nhfun s c p)
  have hG1 : 0 ≤ lightRtGgxSmithG1 α c := by
    unfold lightRtGgxSmithG1; rw [if_neg (not_le.mpr hc)]; positivity
  obtain ⟨hF0, hF1⟩ := lightRtSchlick_bounds f0 f90 (Real.sqrt (2 * Tfun s c p) / 2) h0 h0' h90 h90'
  obtain ⟨hG0, hG1'⟩ := lightRtGgxSmithG2_bounds α c (hgt p) hc.le hc1 hw.le hw1
  have hG2 := lightRtGgxSmithG2_le_G1 α c (hgt p) hc hc1 hw hw1
  have hnot : ¬ (c ≤ 0 ∨ hgt p ≤ 0) := by push_neg; exact ⟨hc, hw⟩
  unfold lobeDisc lightRtGgxSpecular
  rw [if_neg hnot]
  have hb : 0 ≤ lightRtGgxD α (nhfun s c p) / (4 * c * hgt p) := by positivity
  have hexpr : lightRtSchlick f0 f90 (Real.sqrt (2 * Tfun s c p) / 2) * lightRtGgxD α (nhfun s c p) *
      lightRtGgxSmithG2 α c (hgt p) / (4 * c * hgt p) =
      (lightRtSchlick f0 f90 (Real.sqrt (2 * Tfun s c p) / 2) * lightRtGgxSmithG2 α c (hgt p)) *
        (lightRtGgxD α (nhfun s c p) / (4 * c * hgt p)) := by ring
  rw [hexpr]
  calc _ ≤ (lightRtSchlick f0 f90 (Real.sqrt (2 * Tfun s c p) / 2) * lightRtGgxSmithG1 α c) *
          (lightRtGgxD α (nhfun s c p) / (4 * c * hgt p)) := by
        apply mul_le_mul_of_nonneg_right _ hb
        exact mul_le_mul_of_nonneg_left hG2 hF0
    _ ≤ 1 * lightRtGgxSmithG1 α c * (lightRtGgxD α (nhfun s c p) / (4 * c * hgt p)) := by
        apply mul_le_mul_of_nonneg_right _ hb
        exact mul_le_mul_of_nonneg_right hF1 hG1
    _ = _ := by ring

/-- **GGX specular albedo, every view direction.** For the outgoing direction `wo = (s, 0, c)`
above the surface (`s ≥ 0`, `c > 0`, `s² + c² = 1`), any roughness `α > 0` and Fresnel endpoints in
`[0, 1]`, the directional albedo `∫_{x²+y²<1} f(wi, wo) dx dy` (the integral of
`f cos θi dω_i` over the upper hemisphere, in projected-disc coordinates) is at most 1. -/
theorem ggxAlbedoDisc_le_one (α f0 f90 s c : ℝ) (hα : 0 < α) (hs : 0 ≤ s) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) (h0 : 0 ≤ f0) (h0' : f0 ≤ 1) (h90 : 0 ≤ f90) (h90' : f90 ≤ 1) :
    ∫⁻ p in discU, ENNReal.ofReal (lobeDisc α f0 f90 s c p) ≤ 1 := by
  set lo := Real.sqrt (α ^ 2 + (1 - α ^ 2) * c ^ 2) with hlo
  have hlopos : 0 ≤ lo := Real.sqrt_nonneg _
  have hden : 0 < c + lo := by linarith
  set G1 := lightRtGgxSmithG1 α c with hG1def
  have hG1val : G1 = 2 * c / (c + lo) := by
    rw [hG1def]; unfold lightRtGgxSmithG1; rw [if_neg (not_le.mpr hc)]
  have hG1nn : 0 ≤ G1 := by rw [hG1val]; positivity
  have hK : 0 ≤ G1 / (4 * c) := by positivity
  calc ∫⁻ p in discU, ENNReal.ofReal (lobeDisc α f0 f90 s c p)
      ≤ ∫⁻ p in discU, ENNReal.ofReal (G1 / (4 * c)) *
          ENNReal.ofReal (lightRtGgxD α (nhfun s c p) / hgt p) := by
        apply setLIntegral_mono' measurableSet_discU
        intro p hp
        have hw := hgt_pos p hp
        rw [← ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        refine (lobeDisc_le α f0 f90 s c hα hs hc hsc h0 h0' h90 h90' p hp).trans (le_of_eq ?_)
        field_simp
        rw [hG1def]
    _ = ENNReal.ofReal (G1 / (4 * c)) *
          ∫⁻ p in discU, ENNReal.ofReal (lightRtGgxD α (nhfun s c p) / hgt p) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (G1 / (4 * c)) * (4 * ENNReal.ofReal ((c + lo) / 2)) := by
        gcongr
        exact half_vector_bound α s c hα hs hc hsc
    _ = 1 := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity), hG1val]
        have : 2 * c / (c + lo) / (4 * c) * 4 * ((c + lo) / 2) = 1 := by field_simp
        rw [this]; simp

end MtlxSpec
