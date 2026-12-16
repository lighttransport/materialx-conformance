import MtlxSpec.LobeErrorCalculus
import Mathlib.Analysis.Normed.Module.Basic

/-! EXT-SUPPORT: EXT-003 — rounding error of `lb_normalize`, the normalization `lb_half` applies to the
stretched view and again to its result.

`lb_normalize(a)` computes `l = sqrtf((a.x*a.x + a.y*a.y) + a.z*a.z)` and divides each component by
`l`. Every term of the sum is nonnegative, so the relative errors of the three products, the two
sums and the square root add up without cancellation, and each output component has relative error
`≈ 5 u` against the exact `a_i / ‖a‖`, whatever the size of `‖a‖` (as long as no intermediate value
leaves the normal range, which the `Fl` hypotheses carry). The error of a normalized vector against
the normalization of a *different* input is the second statement:
`‖â/‖â‖ − a/‖a‖‖ ≤ 2 ‖â − a‖ / ‖a‖`. -/

namespace MtlxSpec.LightBsdf.NormalizeRel

open MtlxSpec.LobeError

/-- The rounding steps that produce the length `l = sqrtf((x x + y y) + z z)` of `lb_normalize`. -/
structure LengthSteps (u x y z p1 p2 p3 q1 q2 l : ℝ) : Prop where
  m1 : Fl u (x * x) p1
  m2 : Fl u (y * y) p2
  m3 : Fl u (z * z) p3
  a1 : Fl u (p1 + p2) q1
  a2 : Fl u (q1 + p3) q2
  sq : Fl u (Real.sqrt q2) l

/-- The computed length has relative error at most `4.002 u`. -/
theorem length_rel {u x y z p1 p2 p3 q1 q2 l : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (h : LengthSteps u x y z p1 p2 p3 q1 q2 l) :
    |l - Real.sqrt (x * x + y * y + z * z)| ≤ 4002 / 1000 * u * Real.sqrt (x * x + y * y + z * z) := by
  have r0 : ∀ t : ℝ, MtlxSpec.LobeError.Rel t t 0 := fun t => by simp [MtlxSpec.LobeError.Rel]
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  have hy2 : 0 ≤ y * y := mul_self_nonneg y
  have hz2 : 0 ≤ z * z := mul_self_nonneg z
  have e1 : MtlxSpec.LobeError.Rel (x * x) p1 u := by
    simpa using rel_mul hu0 le_rfl le_rfl (r0 x) (r0 x) h.m1
  have e2 : MtlxSpec.LobeError.Rel (y * y) p2 u := by
    simpa using rel_mul hu0 le_rfl le_rfl (r0 y) (r0 y) h.m2
  have e3 : MtlxSpec.LobeError.Rel (z * z) p3 u := by
    simpa using rel_mul hu0 le_rfl le_rfl (r0 z) (r0 z) h.m3
  have hu6 : u ≤ 1 / 16000000 := by linarith
  have e12 := rel_add_nonneg hu0 hu0 hu0 hx2 hy2 e1 e2 h.a1
  rw [max_self] at e12
  have hm : max (u + u * (1 + u)) u = u + u * (1 + u) := max_eq_left (by nlinarith)
  have e123 := rel_add_nonneg hu0 (by positivity) hu0 (add_nonneg hx2 hy2) hz2 e12 e3 h.a2
  rw [hm] at e123
  set b3 : ℝ := u + u * (1 + u) + u * (1 + (u + u * (1 + u))) with hb3d
  have hb3 : b3 ≤ 3001 / 1000 * u := by
    rw [hb3d]; nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) hu0]
  have hb30 : 0 ≤ b3 := by rw [hb3d]; positivity
  have hb31 : b3 ≤ 1 := by linarith
  have e4 := rel_sqrt hu0 hb30 hb31 (by positivity : 0 ≤ x * x + y * y + z * z) e123 h.sq
  unfold MtlxSpec.LobeError.Rel at e4
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e4
  refine e4.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  nlinarith [mul_nonneg hu0 hb30]

/-- One output component of `lb_normalize`: `o = fl(t / l)` with `l` of relative error `4.002 u`. -/
theorem div_component_rel {u t l o N : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hN : 0 < N)
    (hl : |l - Real.sqrt N| ≤ 4002 / 1000 * u * Real.sqrt N) (dv : Fl u (t / l) o) :
    |o - t / Real.sqrt N| ≤ 51 / 10 * u * |t / Real.sqrt N| := by
  have r0 : ∀ t : ℝ, MtlxSpec.LobeError.Rel t t 0 := fun t => by simp [MtlxSpec.LobeError.Rel]
  have hsq0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hb40 : 0 ≤ 4002 / 1000 * u := by positivity
  have hb41 : 4002 / 1000 * u < 1 := by linarith
  have e4 : MtlxSpec.LobeError.Rel (Real.sqrt N) l (4002 / 1000 * u) := by
    unfold MtlxSpec.LobeError.Rel; rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hl
  have e5 := rel_div hu0 le_rfl hb40 hb41 hsq0 (r0 t) e4 dv
  unfold MtlxSpec.LobeError.Rel at e5
  have hε : ((1 + 0) * (1 + u) + 4002 / 1000 * u - 1) / (1 - 4002 / 1000 * u) + 0 ≤ 51 / 10 * u := by
    rw [add_zero, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hu0 hu0]
  exact e5.trans (mul_le_mul_of_nonneg_right hε (abs_nonneg _))

/-- Normalization is 2-Lipschitz relative to the length of the exact input:
`‖w/‖w‖ − v/‖v‖‖ ≤ 2 ‖w − v‖ / ‖v‖`. In `lb_half` the last `lb_normalize` therefore turns an
absolute error `δ` of its input into at most `2 δ / m` of the output, `m` the exact input length. -/
theorem normalize_perturb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E) (hv : v ≠ 0) :
    ‖‖w‖⁻¹ • w - ‖v‖⁻¹ • v‖ ≤ 2 * ‖w - v‖ / ‖v‖ := by
  have ha : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_cases hw : w = 0
  · subst hw
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ ha.ne']
    have : ‖v‖ * ‖v‖⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    rw [div_eq_mul_inv]
    nlinarith [this]
  · have hb : 0 < ‖w‖ := norm_pos_iff.2 hw
    have key : ‖w‖⁻¹ • w - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (w - v) + (‖w‖⁻¹ - ‖v‖⁻¹) • w := by
      rw [smul_sub, sub_smul]; abel
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
    have h1 : |‖w‖⁻¹ - ‖v‖⁻¹| * ‖w‖ = |‖v‖ - ‖w‖| / ‖v‖ := by
      have : ‖w‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖w‖) / (‖v‖ * ‖w‖) := by field_simp
      rw [this, abs_div, abs_of_pos (mul_pos ha hb)]
      field_simp
    have h2 : |‖v‖ - ‖w‖| ≤ ‖w - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le w v
    rw [h1, div_eq_mul_inv, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_right h2 (inv_pos.2 ha).le
    linarith [mul_comm ‖v‖⁻¹ ‖w - v‖]

end MtlxSpec.LightBsdf.NormalizeRel
