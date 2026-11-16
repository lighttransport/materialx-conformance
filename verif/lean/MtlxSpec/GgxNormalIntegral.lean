import MtlxSpec.GgxNormalExpr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Certified cell integrals for normal-view GGX power
An accepted expression enclosure bounds every point in a cell. A cell with an
unresolved branch can instead use the analytic nonnegative density bound 2t;
its upper mass is b²-a², including the exact grazing endpoint.
-/
namespace MtlxSpec.Certified
open MeasureTheory Set intervalIntegral Binary32

 theorem Expr.measurable (e : Expr) (env : Nat → ℝ → ℝ)
    (he : ∀ n, Measurable (env n)) : Measurable (fun t => e.real (fun n => env n t)) := by
  induction e with
  | var n => exact he n
  | lit x => exact measurable_const
  | neg a ih => exact ih.neg
  | add a b ia ib => exact ia.add ib
  | sub a b ia ib => exact ia.sub ib
  | mul a b ia ib => exact ia.mul ib
  | inv a ih => exact measurable_const.div ih
  | divide a b ia ib => exact ia.div ib
  | sqrt a ih => exact ih.sqrt
  | ifLE0 c a b ic ia ib => exact ia.ite (measurableSet_le ic measurable_const) ib

 theorem normalDensity_measurable (alpha eta : ℝ) :
    Measurable (normalGgxJointDensity alpha eta) := by
  have h := normalJointDensityExpr.measurable
    (fun n t => if n=0 then t else if n=1 then alpha else eta)
    (by intro n; split_ifs <;> first | exact measurable_id | exact measurable_const)
  simpa only [normalJointDensityExpr_real, ite_true, Nat.reduceEqDiff, ite_false] using h

 theorem normalDensity_integrable (alpha eta a b : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (he : 0 ≤ eta)
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    IntervalIntegrable (normalGgxJointDensity alpha eta) volume a b := by
  apply (intervalIntegrable_const (c := (2:ℝ))).mono_fun'
    (normalDensity_measurable alpha eta).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using ht)
  obtain ⟨hl,hu⟩ := normalGgxJointDensity_range alpha eta t ha ha1 he
    ⟨le_trans ha0 ht'.1,le_trans ht'.2 hb1⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  linarith [ht'.2]

 theorem normalDensity_fallback (alpha eta a b : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (he : 0 ≤ eta)
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    0 ≤ (∫ t in a..b, normalGgxJointDensity alpha eta t) ∧
    (∫ t in a..b, normalGgxJointDensity alpha eta t) ≤ b^2-a^2 := by
  have hf := normalDensity_integrable alpha eta a b ha ha1 he hab ha0 hb1
  have hr (t : ℝ) (ht : t ∈ Icc a b) := normalGgxJointDensity_range alpha eta t ha ha1 he
    ⟨le_trans ha0 ht.1,le_trans ht.2 hb1⟩
  constructor
  · have h := integral_mono_on hab (intervalIntegrable_const (c := (0:ℝ))) hf
      (fun t ht => (hr t ht).1)
    simpa using h
  · have h := integral_mono_on hab hf
      ((continuous_const.mul continuous_id : Continuous (fun t : ℝ => (2:ℝ)*t)).intervalIntegrable a b)
      (fun t ht => (hr t ht).2)
    have hi : (∫ t in a..b, (2:ℝ)*t) = b^2-a^2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    change (∫ t in a..b, normalGgxJointDensity alpha eta t) ≤ (∫ t in a..b, (2:ℝ)*t) at h
    rwa [hi] at h

 theorem expression_cell_integral (e : Expr) (box : Nat → Enclosure)
    (env : Nat → ℝ → ℝ) (a b : ℝ) (out : Enclosure)
    (hab : a ≤ b) (he : e.range box=some out)
    (hbox : ∀ t ∈ Icc a b, ∀ n, (box n).Contains (env n t))
    (hf : IntervalIntegrable (fun t => e.real (fun n => env n t)) volume a b) :
    (b-a)*(value out.lower:ℝ) ≤ (∫ t in a..b, e.real (fun n => env n t)) ∧
    (∫ t in a..b, e.real (fun n => env n t)) ≤ (b-a)*(value out.upper:ℝ) := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) := e.range_sound box (fun n => env n t) (hbox t ht) out he
  constructor
  · have h := integral_mono_on hab (intervalIntegrable_const (c := (value out.lower:ℝ))) hf
      (fun t ht => (hp t ht).2.1)
    simpa using h
  · have h := integral_mono_on hab hf (intervalIntegrable_const (c := (value out.upper:ℝ)))
      (fun t ht => (hp t ht).2.2)
    simpa using h

end MtlxSpec.Certified
