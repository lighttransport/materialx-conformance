import MtlxSpec.EnergyDisc
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint reflected/transmitted power budgets
SPEC: MaterialX.PBRSpec.md L572-590
These are power fractions under a normalized visible-normal measure, not
pointwise bounds on BRDF/BTDF values. Concrete directional/Jacobian adapters
must establish that measure and the radiance/importance convention separately.
-/
namespace MtlxSpec
open MeasureTheory

/-- The legacy transmission-only formula is conservative when its denominator
really is the single-scatter reflected-plus-transmitted power, bounded by one.
A sampled/interpolated table does not automatically satisfy that premise. -/
theorem transmission_only_compensation_le_one (r t : ℝ) (hr : 0 ≤ r)
    (he0 : 0 < r+t) (he1 : r+t ≤ 1) : r+t/(r+t) ≤ 1 := by
  have hid : r+t/(r+t)=1-r*(1-(r+t))/(r+t) := by field_simp; ring
  rw [hid]
  have hnon := div_nonneg (mul_nonneg hr (sub_nonneg.mpr he1)) he0.le
  linarith

/-- Joint normalization uses an upper enclosure of actual power, not a fitted
mean estimate. The reserve covers a separately established numerical budget. -/
theorem joint_compensation_budget (r t upper reserve : ℝ)
    (hupper : 0 < upper) (henclosure : r+t ≤ upper)
    (hreserve0 : 0 ≤ reserve) (hreserve1 : reserve ≤ 1) :
    r*((1-reserve)/upper)+t*((1-reserve)/upper) ≤ 1-reserve := by
  have hc : 0 ≤ (1-reserve)/upper := div_nonneg (sub_nonneg.mpr hreserve1) hupper.le
  have h := mul_le_mul_of_nonneg_right henclosure hc
  have he : upper*((1-reserve)/upper)=1-reserve := by field_simp
  rw [he] at h
  nlinarith

theorem joint_compensation_le_one (r t upper reserve : ℝ)
    (hupper : 0 < upper) (henclosure : r+t ≤ upper)
    (hreserve0 : 0 ≤ reserve) (hreserve1 : reserve ≤ 1) :
    r*((1-reserve)/upper)+t*((1-reserve)/upper) ≤ 1 :=
  (joint_compensation_budget r t upper reserve hupper henclosure hreserve0 hreserve1).trans
    (by linarith)

/-- Reflection and transmission share Fresnel's partition; rejected directions
and Smith visibility can only reduce either branch's transported power. -/
theorem dielectric_fraction_budget (f mr mt : ℝ) (hf : 0 ≤ f ∧ f ≤ 1)
    (hr : 0 ≤ mr ∧ mr ≤ 1) (ht : 0 ≤ mt ∧ mt ≤ 1) :
    0 ≤ f*mr ∧ 0 ≤ (1-f)*mt ∧ f*mr+(1-f)*mt ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left hr.2 hf.1
  have h2 := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hf.2)
  exact ⟨mul_nonneg hf.1 hr.1,mul_nonneg (sub_nonneg.mpr hf.2) ht.1,by linarith⟩

/-- Integration under a normalized proposal proves the joint power bound.
This theorem applies to visible-normal proposals once their normalization is proved. -/
theorem dielectric_integrated_budget {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (f mr mt : S → ℝ)
    (hf : Measurable f) (hr : Measurable mr) (ht : Measurable mt)
    (hfb : ∀ q, 0 ≤ f q ∧ f q ≤ 1)
    (hrb : ∀ q, 0 ≤ mr q ∧ mr q ≤ 1) (htb : ∀ q, 0 ≤ mt q ∧ mt q ≤ 1) :
    0 ≤ (∫ q, f q*mr q ∂μ) ∧ 0 ≤ (∫ q, (1-f q)*mt q ∂μ) ∧
      (∫ q, f q*mr q ∂μ)+(∫ q, (1-f q)*mt q ∂μ) ≤ 1 := by
  have hpoint := fun q => dielectric_fraction_budget (f q) (mr q) (mt q) (hfb q) (hrb q) (htb q)
  have hir : Integrable (fun q => f q*mr q) μ := by
    apply (integrable_const (1:ℝ)).mono' (hf.mul hr).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      change |f q*mr q| ≤ 1
      rw [abs_of_nonneg (hpoint q).1]
      have h := (hpoint q).2.2
      linarith [(hpoint q).2.1]
  have hit : Integrable (fun q => (1-f q)*mt q) μ := by
    apply (integrable_const (1:ℝ)).mono' ((measurable_const.sub hf).mul ht).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      change |(1-f q)*mt q| ≤ 1
      rw [abs_of_nonneg (hpoint q).2.1]
      have h := (hpoint q).2.2
      linarith [(hpoint q).1]
  refine ⟨integral_nonneg (fun q => (hpoint q).1),integral_nonneg (fun q => (hpoint q).2.1), ?_⟩
  rw [← integral_add hir hit]
  have h := integral_mono (hir.add hit) (integrable_const (1:ℝ)) (fun q => (hpoint q).2.2)
  simpa using h

/-- A table underestimate can invalidate the legacy formula even though true
single-scatter energy is below one. This is distinct from an algebraic defect. -/
theorem underestimated_table_counterexample :
    (1/5:ℝ)+(1/2)/(1/2) > 1 ∧ (1/5:ℝ)+(1/2) ≤ 1 := by norm_num

end MtlxSpec
